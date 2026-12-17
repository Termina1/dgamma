module DGamma.CP5ExactProjectedGuards

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactProjectedRows
import DGamma.CP5L3R46LookupAtMember
import DGamma.CP5L3R46MemberAtLookup
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 disjointAtEntry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (p : CoeffectSpec key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (actor : name) -> (row : Fiber name key value world error) -> Elem (Bind actor row) entries ->
  provisionsDisjointFrom @{ke} {name} {value} {world} {error} p entries = True -> not (provisionOverlap @{ke} p (componentProvisions (fiberComponent row))) = True
disjointAtEntry ke p (Bind actor row :: tail) actor row Here valid = boolAndLeft _ _ valid
disjointAtEntry ke p (Bind _ _ :: tail) actor row (There later) valid = disjointAtEntry ke p tail actor row later (boolAndRight _ _ valid)

0 disjointByEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (p : CoeffectSpec key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  ((actor : name) -> (row : Fiber name key value world error) -> Elem (Bind actor row) entries ->
    not (provisionOverlap @{ke} p (componentProvisions (fiberComponent row))) = True) ->
  provisionsDisjointFrom @{ke} {name} {value} {world} {error} p entries = True
disjointByEntries ke p [] each = Refl
disjointByEntries ke p (Bind actor row :: tail) each = rewrite each actor row Here in
  disjointByEntries ke p tail (\other, fiber, later => each other fiber (There later))

||| Dropping entries and/or replacing their runtime by Inactive cannot add
||| a declaration collision. Every tested declaration comes from the source.
export
0 exactProjectedDisjoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} ->
  {first, final, projected : SystemState name key value world error} -> {suffix : Transitions first final} ->
  ExactCutProjection ne withdrawn suffix projected -> (p : CoeffectSpec key) ->
  provisionsDisjointFrom @{ke} {name} {value} {world} {error} p (bindings (registry first)) = True ->
  provisionsDisjointFrom @{ke} {name} {value} {world} {error} p (bindings (registry projected)) = True
exactProjectedDisjoint {name} {key} {world} {error} {value} {ne} {ke} {withdrawn} {first} {projected} {suffix} frame p valid =
  disjointByEntries ke p (registryFibers (registry projected)) each
  where
    0 each : (actor : name) -> (row : Fiber name key value world error) -> Elem (Bind actor row) (registryFibers (registry projected)) ->
      not (provisionOverlap @{ke} p (componentProvisions (fiberComponent row))) = True
    each actor row member = case exactProjectedMetadata row (replace
      {p = \seen => ExactProjectedRow withdrawn actor (exactFinalMask ne suffix actor)
        (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry first)) seen}
      (l3r46LookupAtMember ne (registry projected) actor row member) (frame actor)) of
        (old ** (oldFound, componentSame, _, _)) => rewrite componentSame in
          disjointAtEntry ke p (registryFibers (registry first)) actor old (l3r46MemberAtLookup ne (registry first) actor old oldFound) valid

0 noChildByEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (parent : name) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  ((actor : name) -> (row : Fiber name key value world error) -> Elem (Bind actor row) entries ->
    Not (fiberParent row = ChildOf parent)) ->
  hasChildIn @{ne} {name} {key} {value} {world} {error} parent entries = False
noChildByEntries ne parent [] each = Refl
noChildByEntries ne parent (Bind actor (MkFiber component Root bit table life) :: rest) each =
  noChildByEntries ne parent rest (\n, row, later => each n row (There later))
noChildByEntries ne parent (Bind actor (MkFiber component (ChildOf above) bit table life) :: rest) each
    with (decEq @{ne} parent above)
  noChildByEntries ne parent (Bind actor (MkFiber component (ChildOf parent) bit table life) :: rest) each | Yes Refl =
    void (each actor (MkFiber component (ChildOf parent) bit table life) Here Refl)
  noChildByEntries ne parent (Bind actor (MkFiber component (ChildOf above) bit table life) :: rest) each | No apart =
    noChildByEntries ne parent rest (\n, row, later => each n row (There later))

||| A replay does not add a child pointer, so a reached childless actor
||| remains childless at the projected removal cut.
export
0 exactProjectedChildless :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {withdrawn : List name} ->
  {first, final, projected : SystemState name key value world error} -> {suffix : Transitions first final} ->
  ExactCutProjection ne withdrawn suffix projected -> (actor : name) ->
  hasChild @{ne} {name} {key} {value} {world} {error} actor (registry first) = False ->
  hasChild @{ne} {name} {key} {value} {world} {error} actor (registry projected) = False
exactProjectedChildless {name} {key} {world} {error} {value} {ne} {withdrawn} {first} {projected} {suffix} frame actor childless =
  noChildByEntries ne actor (registryFibers (registry projected)) each
  where
    0 each : (child : name) -> (row : Fiber name key value world error) -> Elem (Bind child row) (registryFibers (registry projected)) ->
      Not (fiberParent row = ChildOf actor)
    each child row member links = case exactProjectedMetadata row (replace
      {p = \seen => ExactProjectedRow withdrawn child (exactFinalMask ne suffix child)
        (lookupFiber {name} {key} {world} {error} {value} @{ne} child (registry first)) seen}
      (l3r46LookupAtMember ne (registry projected) child row member) (frame child)) of
        (old ** (oldFound, _, sameParent, _)) => noChildLookupParentDistinct ne actor child old (registry first)
          childless oldFound (trans (sym sameParent) links)

public export
0 ExactParentSurvives : {name : Type} -> List name -> Parent name -> Type
ExactParentSurvives withdrawn Root = Unit
ExactParentSurvives withdrawn (ChildOf above) = Not (Elem above withdrawn)

export
0 exactProjectedParentPresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {withdrawn : List name} ->
  {first, final, projected : SystemState name key value world error} -> {suffix : Transitions first final} ->
  ExactCutProjection ne withdrawn suffix projected -> (parent : Parent name) -> ExactParentSurvives withdrawn parent ->
  parentPresent @{ne} {name} {key} {value} {world} {error} parent (registry first) = True ->
  parentPresent @{ne} {name} {key} {value} {world} {error} parent (registry projected) = True
exactProjectedParentPresent frame Root () yes = Refl
exactProjectedParentPresent {name} {key} {world} {error} {value} {ne} {withdrawn} {first} {projected} {suffix}
    frame (ChildOf parent) outside yes = read (lookupFiber @{ne} parent (registry first)) Refl yes
  where
    0 read : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} parent (registry first) = seen ->
      isJust seen = True -> parentPresent @{ne} {name} {key} {value} {world} {error} (ChildOf parent) (registry projected) = True
    read Nothing _ Refl impossible
    read (Just cell) found _ = case exactProjectedPresent cell (replace
      {p = \seen => ExactProjectedRow withdrawn parent (exactFinalMask ne suffix parent) seen
        (lookupFiber {name} {key} {world} {error} {value} @{ne} parent (registry projected))} found (frame parent)) outside of
          (_ ** projectedFound) => cong isJust projectedFound
