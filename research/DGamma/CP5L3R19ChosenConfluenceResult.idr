module DGamma.CP5L3R19ChosenConfluenceResult

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import Decidable.Equality

%default total
%unbound_implicits off

||| Late split: return CP3 schedules and the original historical tree,
||| together with the R18 chosen raw map, both scopes, and exact endpoint
||| equivalence. There is deliberately no full CurrentEndpointRenaming
||| field at the chosen map. The original CP3 input witness is unchanged.
public export
record L3R19ChosenConfluenceResult
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, endL, endR : SystemState name key value world error}
  {left : Transitions initial endL} {right : Transitions initial endR}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) where
  constructor MkL3R19ChosenConfluenceResult
  chosenLeftCanonical : CanonicalSchedule name key world error value protocol nameEq keyEq left
  chosenRightCanonical : CanonicalSchedule name key world error value protocol nameEq keyEq right
  chosenRegistration : RegistrationCorrespondenceByGeneration nameEq
    (generatedGenerationBijection inputs) left right
  0 exactHistory : chosenRegistration = generatedRegistrationTree inputs
  chosenControl : L3R18ChosenEndpoint nameEq keyEq inputs
