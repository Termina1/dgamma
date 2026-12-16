module DGamma.CP5L3R61Capture

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60LandingCapture
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

parameters {name, key, world, error : Type} {value : key -> Type}
           (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
           {first, last : SystemState name key value world error} {whole : Transitions first last}
           (located : LocatedActionOccurrence (LAdvance actor) whole)
           (component : Component key value world error)
           (view : View name (dependencies (componentDependencies component)))
           (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))
           (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)))
           (priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))
  ||| Only a successful physical nonempty Advance contributes a capture.
  ||| Matched Iter/Finish and a missed-target landing share the actual head
  ||| and old accumulator indices, but retain their different destinations.
  public export
  data L3R61Capture : Type where
    L3R61Matched :
      L3R48NativeYield nameEq keyEq actor (locatedTransition located) component view step rest priorUndo ->
      L3R61Capture
    L3R61Landing :
      {parent : Parent name} -> {bit : Bool} ->
      {table : OwnedTable key value (componentProvisions component)} ->
      (native : L3R60LandingCapture nameEq keyEq actor (actionBeforeState located) (actionAfterState located)
        component parent bit table priorUndo view step rest) ->
      (0 edge : locatedTransition located = Fired nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) ->
      L3R61Capture
