module DGamma.CP5L3R48LocatedYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import Decidable.Equality

%default total
%unbound_implicits off

||| Native yield at an exact physical occurrence. The stored transition is
||| tied to its source, capability, callback, and accumulator readbacks.
public export
record L3R48LocatedYield
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  {first, finalState : SystemState name key value world error}
  (tape : Transitions first finalState)
  (component : Component key value world error)
  (view : View name (dependencies (componentDependencies component)))
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) where
  constructor MkL3R48LocatedYield
  atYieldOccurrence : LocatedActionOccurrence (LAdvance actor) tape
  atYieldPriorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)
  atYieldNative : L3R48NativeYield nameEq keyEq actor (locatedTransition atYieldOccurrence) component view step rest atYieldPriorUndo
