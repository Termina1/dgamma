module DGamma.CP5L3R48UndoSpine

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

parameters {name, key, world, error : Type} {value : key -> Type}
           (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
           (component : Component key value world error)
           (view : View name (dependencies (componentDependencies component)))
  ||| Exact original suffix and remaining-program spine. A Frame advances
  ||| only the physical cursor; Yield advances both cursors and pushes its
  ||| own inverse. A real empty Finish consumes no program stage.
  public export
  data L3R48UndoSpine :
    {first, finalState : SystemState name key value world error} ->
    Transitions first finalState ->
    List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
    (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) -> Type where
    L3R48SpineFrame :
      {first, middle, finalState : SystemState name key value world error} ->
      {edge : Transition first middle} -> {tail : Transitions middle finalState} ->
      {program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      (0 role : Either (Not (actor = actionOwner (transitionAction edge))) (transitionAction edge = ORetire actor)) ->
      L3R48UndoSpine tail program startUndo endUndo ->
      L3R48UndoSpine (MoreTransitions edge tail) program startUndo endUndo
    L3R48SpineYield :
      {first, middle, finalState : SystemState name key value world error} ->
      {edge : Transition first middle} -> {tail : Transitions middle finalState} ->
      {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      (yielded : L3R48NativeYield nameEq keyEq actor edge component view step program startUndo) ->
      L3R48UndoSpine tail program (pushLocalUndo @{keyEq} (componentProvisions component) startUndo (stageInverse (nativeEvaluation yielded))) endUndo ->
      L3R48UndoSpine (MoreTransitions edge tail) (step :: program) startUndo endUndo
    L3R48SpineEmptyFinish :
      {first, middle, finalState : SystemState name key value world error} ->
      {tail : Transitions middle finalState} -> {parent : Parent name} -> {bit : Bool} ->
      {table : OwnedTable key value (componentProvisions component)} ->
      {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) first = Just (LFinishTag, middle)) ->
      (0 source : lookupFiber @{nameEq} actor (registry first) =
        Just (MkFiber component parent bit table (Reloading [] startUndo view))) ->
      (0 target : lookupFiber @{nameEq} actor (registry middle) =
        Just (MkFiber component parent bit table (Active startUndo view))) ->
      L3R48UndoSpine tail [] startUndo endUndo ->
      L3R48UndoSpine (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq (LAdvance actor) LFinishTag checked) tail) [] startUndo endUndo
    L3R48SpineDone :
      {first, finalState : SystemState name key value world error} -> {tail : Transitions first finalState} ->
      {parent : Parent name} -> {bit, endBit : Bool} -> {table : OwnedTable key value (componentProvisions component)} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      (0 installed : InstalledTrace name key world error value nameEq keyEq actor tail) ->
      (0 source : lookupFiber @{nameEq} actor (registry first) = Just (MkFiber component parent bit table (Active undo view))) ->
      (0 target : lookupFiber @{nameEq} actor (registry finalState) = Just (MkFiber component parent endBit table (Active undo view))) ->
      L3R48UndoSpine tail [] undo undo
