module DGamma.CP5L3R48StampedYield

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import Decidable.Equality

%default total
%unbound_implicits off

||| The selected physical yield and the original empty-origin generation
||| scan at the precise origin of that very Advance.
public export
record L3R48StampedYield
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  {first, finalState : SystemState name key value world error}
  (tape : Transitions first finalState)
  (component : Component key value world error)
  (view : View name (dependencies (componentDependencies component)))
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)))
  (stamp : RegistrationGeneration name) where
  constructor MkL3R48StampedYield
  0 stampedYield : L3R48LocatedYield nameEq keyEq actor tape component view step rest
  0 yieldCutSite : Nat
  0 yieldCutLive : GenerationEnvironment name
  0 yieldCutScan : GenerationTraceScan nameEq Z [] (beforeActionOccurrence (atYieldOccurrence stampedYield)) yieldCutSite yieldCutLive
  0 yieldCutStamp : lookupCurrentGeneration @{nameEq} actor yieldCutLive = Just stamp
