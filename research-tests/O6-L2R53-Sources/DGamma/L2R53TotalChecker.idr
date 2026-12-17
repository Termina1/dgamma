module DGamma.L2R53TotalChecker

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| Missing or non-Active actor cells are vacuous. An Active cell is tested
||| against the table it really owns, using its own component's declarations.
public export
actorTableTotal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> Maybe (Fiber name key value world error) -> Bool
actorTableTotal ke Nothing = True
actorTableTotal ke (Just fiber) = if isActive (fiberLifecycle fiber)
  then all (\key => isJust (lookupBinding @{ke} key (ownedValues (fiberTable fiber))))
    (dependencies (componentProvisions (fiberComponent fiber)))
  else True

||| Check only the owner of the actual edge, at its own actual after-state.
public export
checkedActorTable : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {before, after : SystemState name key value world error} -> Transition before after -> Bool
checkedActorTable ne ke {after} edge = actorTableTotal ke
  (lookupFiber @{ne} (actionOwner (transitionAction edge)) (registry after))

||| Translate a checked actual lookup to CP3's per-transition totality.
||| No endpoint hypothesis is promoted to a whole-trace fact.
public export
0 checkedActorTableSound : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {before, after : SystemState name key value world error} ->
  (edge : Transition before after) -> checkedActorTable ne ke edge = True ->
  TransitionComponentTotal ne ke edge
checkedActorTableSound {name} {key} {world} {error} {value} ne ke {after} edge result =
  observed (lookupFiber @{ne} (actionOwner (transitionAction edge)) (registry after)) Refl result
  where
  0 conjuncts : (x,y : Bool) -> x && y = True -> (x = True, y = True)
  conjuncts True y checked = (Refl, checked)
  conjuncts False _ Refl impossible

  0 foldingLive : (p : key -> Bool) -> (initial : Bool) -> (keys : List key) ->
    foldl (\seen, next => seen && p next) initial keys = True -> initial = True
  foldingLive p initial [] checked = checked
  foldingLive p initial (head :: tail) checked = fst
    (conjuncts initial (p head) (foldingLive p (initial && p head) tail checked))

  0 inFold : (p : key -> Bool) -> (initial : Bool) -> (keys : List key) ->
    foldl (\seen, next => seen && p next) initial keys = True ->
    (item : key) -> Elem item keys -> p item = True
  inFold p initial [] checked item present = absurd present
  inFold p initial (head :: tail) checked _ Here = snd
    (conjuncts initial (p head) (foldingLive p (initial && p head) tail checked))
  inFold p initial (head :: tail) checked item (There further) =
    inFold p (initial && p head) tail checked item further

  0 inEvery : (p : key -> Bool) -> (keys : List key) ->
    all p keys = True -> (item : key) -> Elem item keys -> p item = True
  inEvery p keys checked = inFold p True keys checked

  0 atKnown : (fiber : Fiber name key value world error) ->
    actorTableTotal ke (Just fiber) = True -> (0 live : isActive (fiberLifecycle fiber) = True) ->
    ActiveFiberProvidesAll ke fiber
  atKnown (MkFiber comp parent retired table (Inactive reason)) checked Refl impossible
  atKnown (MkFiber comp parent retired table (Reloading steps undo view)) checked Refl impossible
  atKnown (MkFiber comp parent retired table (Unloading undo view reason)) checked Refl impossible
  atKnown (MkFiber comp parent retired table (Active undo view)) checked Refl = inEvery
    (\item => isJust (lookupBinding @{ke} item (ownedValues table)))
    (dependencies (componentProvisions comp)) checked

  0 observed : (actual : Maybe (Fiber name key value world error)) ->
    (0 found : lookupFiber @{ne} (actionOwner (transitionAction edge)) (registry after) = actual) ->
    actorTableTotal ke actual = True -> TransitionComponentTotal ne ke edge
  observed Nothing found _ fiber selected _ = absurd (trans (sym found) selected)
  observed (Just actual) found checked fiber selected live =
    case justInjective (trans (sym found) selected) of Refl => atKnown actual checked live

||| Proof-time fold over the native telescope, whose internal states are
||| erased at runtime. The per-edge check is executable when handed its
||| actual after-state as runtime data, not recovered from an erased index.
public export
0 traceActorTablesTotal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {first, last : SystemState name key value world error} -> Transitions first last -> Bool
traceActorTablesTotal ne ke NoTransitions = True
traceActorTablesTotal ne ke (MoreTransitions edge rest) =
  checkedActorTable ne ke edge && traceActorTablesTotal ne ke rest

||| The finite check reflects the intended CP3 Type, not a surrogate model.
public export
0 traceActorTablesSound : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> traceActorTablesTotal ne ke trace = True ->
  TraceComponentsTotal ne ke trace
traceActorTablesSound ne ke NoTransitions _ = TraceComponentsTotalEnd
traceActorTablesSound ne ke (MoreTransitions edge rest) checked =
  case trueConjunction (checkedActorTable ne ke edge) (traceActorTablesTotal ne ke rest) checked of
    (edgeChecked, restChecked) => TraceComponentsTotalStep edge rest
      (checkedActorTableSound ne ke edge edgeChecked) (traceActorTablesSound ne ke rest restChecked)
  where
  0 trueConjunction : (head, remaining : Bool) -> head && remaining = True -> (head = True, remaining = True)
  trueConjunction True remaining evidence = (Refl, evidence)
  trueConjunction False _ Refl impossible

||| Combine certificates along the literal native splice.
public export
0 appendComponentTotality : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transitions first middle) -> (right : Transitions middle last) ->
  TraceComponentsTotal ne ke left -> TraceComponentsTotal ne ke right ->
  TraceComponentsTotal ne ke (appendTransitions left right)
appendComponentTotality ne ke NoTransitions right TraceComponentsTotalEnd r = r
appendComponentTotality ne ke _ right (TraceComponentsTotalStep edge rest local tail) r =
  TraceComponentsTotalStep edge (appendTransitions rest right) local
    (appendComponentTotality ne ke rest right tail r)
