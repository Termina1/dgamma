module DGamma.CP5L3R51OffsetBoundary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48NativeYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

parameters {name, key, world, error : Type} {value : key -> Type}
           (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
           (component : Component key value world error)
           (view : View name (dependencies (componentDependencies component)))
  ||| Relative to the installed suffix: offset zero anchors at its opening
  ||| cut; a positive offset anchors right after a retained own native yield.
  public export
  data L3R51OffsetBoundary :
    {start, anchor : SystemState name key value world error} ->
    Transitions start anchor -> Nat -> Type where
    L3R51AtOpening : {0 start : SystemState name key value world error} ->
      L3R51OffsetBoundary (NoTransitions {state = start}) Z
    L3R51AfterYield :
      {0 start, before, anchor : SystemState name key value world error} ->
      {0 edge : Transition before anchor} -> {0 earlier : Nat} ->
      {0 step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {0 rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      {0 undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      (0 prior : Transitions start before) ->
      (0 native : L3R48NativeYield nameEq keyEq actor edge component view step rest undo) ->
      L3R51OffsetBoundary (appendTransitions prior (MoreTransitions edge NoTransitions)) (S earlier)
