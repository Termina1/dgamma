module DGamma.L2R24Lifetime

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R22SelectedObservations
import DGamma.L2R23ChainWord
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Presence and immutable registration metadata; neither the owned table nor
||| the (possibly function-valued) run-time lifecycle is returned.
public export
declarationView : {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (Fiber name key value world error) -> Maybe (Parent name, Component key value world error)
declarationView Nothing = Nothing
declarationView (Just fiber) = Just (fiberParent fiber, fiberComponent fiber)

public export
declarationAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> SystemState name key value world error -> Maybe (Parent name, Component key value world error)
declarationAt {name} {key} {world} {error} {value} observer actor source =
  declarationView (lookupFiber {name} {key} {world} {error} {value} @{observer} actor (registry source))

||| The local update's static evidence, not the particular run-time values of
||| its fibers, preserves the observer's declaration. This covers any own
||| replacement (including lifecycle rules); insert/delete contradict presence
||| at one endpoint under the independently chosen lawful lookup dictionary.
export
0 localEditRetainsStatic : {name, key, world, error : Type} -> {value : key -> Type} ->
  (reader, writer : DecEq name) -> (actor : name) ->
  (source : Registry name key value world error) -> {target : Registry name key value world error} ->
  (update : RegistryLocalUpdate name key world error value writer actor source target) ->
  (0 beforePresent : Not (declarationView (lookupFiber {name} {key} {world} {error} {value} @{reader} actor source) = Nothing)) ->
  (0 afterPresent : Not (declarationView (lookupFiber {name} {key} {world} {error} {value} @{reader} actor target) = Nothing)) ->
  declarationView (lookupFiber {name} {key} {world} {error} {value} @{reader} actor target) =
  declarationView (lookupFiber {name} {key} {world} {error} {value} @{reader} actor source)
localEditRetainsStatic reader writer actor source (LocalInsert inserted absent) beforePresent afterPresent =
  void (beforePresent (cong declarationView (trans (lookupFiberDecEqCoherent reader writer actor source) absent)))
localEditRetainsStatic reader writer actor source (LocalReplace next {oldFiber} {oldFound} {staticComponent} {staticParent}) beforePresent afterPresent =
  trans (cong declarationView (trans (lookupFiberDecEqCoherent reader writer actor (replaceBinding @{writer} actor next source))
    (lookupReplacedFiber @{writer} actor oldFiber next source oldFound)))
    (trans (cong Just (cong2 (,) staticParent staticComponent))
      (cong declarationView (sym (trans (lookupFiberDecEqCoherent reader writer actor source) oldFound))))
localEditRetainsStatic reader writer actor source LocalDelete beforePresent afterPresent =
  void (afterPresent (cong declarationView
    (trans (lookupFiberDecEqCoherent reader writer actor (deleteBinding @{writer} actor source))
      (DGamma.CP4DeletionSelectedOwn.lookupDeleteSelf @{writer} actor source))))

||| One actual step's immutable lookup for a name present on both sides.
||| The writer dictionaries come from Fired; the observer's dictionary is
||| independent. Own lifecycle/Retire and all foreign changes are covered.
export
0 nativeStepRetainsStatic : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (reader : DecEq name) -> (selected : name) -> (edge : Transition before afterState) ->
  (0 beforePresent : Not (declarationAt reader selected before = Nothing)) ->
  (0 afterPresent : Not (declarationAt reader selected afterState = Nothing)) ->
  declarationAt reader selected afterState = declarationAt reader selected before
nativeStepRetainsStatic {before} {afterState} reader selected (Fired writer ke action tag checked) beforePresent afterPresent =
  observeOwner (decEq @{reader} selected (actionOwner action))
  where
    0 observeOwner : Dec (selected = actionOwner action) ->
      declarationAt reader selected afterState = declarationAt reader selected before
    observeOwner (No foreign) = cong declarationView (foreignLookupSeenAcrossNative reader selected
      (Fired {before} {afterState} writer ke action tag checked) foreign)
    observeOwner (Yes same) = case same of
      Refl => localEditRetainsStatic reader writer (actionOwner action) (registry before)
        (systemRegistryUpdate (applyActionLocalUpdate writer ke action before afterState tag
          (checkedActionProjects writer ke action before afterState tag checked))) beforePresent afterPresent

||| Retire is known to be an own replacement from the actual evaluator
||| success view, so no target-presence assumption is needed here.
export
0 retireRetainsDeclaration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (reader : DecEq name) -> (actor : name) -> (edge : Transition before afterState) ->
  (0 label : transitionAction edge = ORetire actor) ->
  declarationAt reader actor afterState = declarationAt reader actor before
retireRetainsDeclaration {before = MkSystemState ambient source} {afterState} reader actor (Fired ne ke a tag checked) label =
  case label of
    Refl => case retireSuccessView ne ke actor ambient source tag afterState
      (checkedActionProjects ne ke (ORetire actor) (MkSystemState ambient source) afterState tag checked) of
      MkRetireSuccessView old found =>
        trans (cong declarationView (trans (lookupFiberDecEqCoherent reader ne actor (replaceBinding @{ne} actor (retireFiber old) source))
          (lookupReplacedFiber @{ne} actor old (retireFiber old) source found)))
          (trans (cong Just (cong2 (,) (fiberParentRetireHint old) (fiberComponentRetire old)))
            (cong declarationView (sym (trans (lookupFiberDecEqCoherent reader ne actor source) found))))

||| An arbitrary native pre that never removes/rebirths this name, in
||| the subdomain where its only own operations are Retires. The evidence
||| tests labels only; it predicts no end fiber, registry, or scanner result.
export
0 retireForeignPrefixRetainsDeclaration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (reader : DecEq name) -> (actor : name) -> (pre : Transitions first last) ->
  (0 harmless : All (\action => Either (Not (actor = actionOwner action)) (action = ORetire actor)) (chainWord pre)) ->
  declarationAt reader actor last = declarationAt reader actor first
retireForeignPrefixRetainsDeclaration reader actor NoTransitions [] = Refl
retireForeignPrefixRetainsDeclaration {first} reader actor (MoreTransitions (Fired {afterState = mid} ne ke action tag checked) tail) (safe :: rest) =
  trans (retireForeignPrefixRetainsDeclaration reader actor tail rest) (localSafe safe)
  where
    0 localSafe : (0 safe : Either (Not (actor = actionOwner action)) (action = ORetire actor)) ->
      declarationAt reader actor mid = declarationAt reader actor first
    localSafe (Left foreign) = cong declarationView
      (foreignLookupSeenAcrossNative reader actor (Fired {before = first} {afterState = mid} ne ke action tag checked) foreign)
    localSafe (Right equality) = retireRetainsDeclaration reader actor
      (Fired {before = first} {afterState = mid} ne ke action tag checked) equality

||| Decode the release at a real Remove input directly from the immutable
||| components and actual declared provisioning keys, with no lifecycle test.
export
0 releaseFromDeclarationView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (reader : DecEq name) -> (ke : DecEq key) -> (root, child : Component key value world error) ->
  (actor, owner : name) -> (source : SystemState name key value world error) ->
  (0 hasDeclaration : declarationAt reader actor source = Just (ChildOf owner, child)) ->
  (0 overlap : childDeclaredOverlap ke root (ChildOf owner) child = True) ->
  ownChildReleaseStep reader ke root source (ORemove actor) = True
releaseFromDeclarationView {name} {key} {world} {error} {value} reader ke root child actor owner source hasDeclaration overlap =
  observe (lookupFiber {name} {key} {world} {error} {value} @{reader} actor (registry source)) Refl hasDeclaration
  where
    0 observe : (val : Maybe (Fiber name key value world error)) ->
      (0 atSource : lookupFiber {name} {key} {world} {error} {value} @{reader} actor (registry source) = val) ->
      (0 matches : declarationView val = Just (ChildOf owner, child)) ->
      ownChildReleaseStep reader ke root source (ORemove actor) = True
    observe Nothing atSource matches = absurd matches
    observe (Just fiber) atSource matches = rewrite atSource in
      trans (cong (\decl => childDeclaredOverlap ke root (fst decl) (snd decl)) (justInjective matches)) overlap
