module DGamma.CP5L3R9GenerationMinimum

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R9FirstRetirement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Join the ordinal scan to an actual A9 occurrence of this generation.
||| In particular, minimality is not used as evidence of the action kind.
public export
record L3R9GenerationMinimum
  {name, key, world, error : Type} {value : key -> Type}
  {initial, finalState : SystemState name key value world error}
  (nameEq : DecEq name) (tape : Transitions initial finalState)
  (stamp : RegistrationGeneration name) where
  constructor MkL3R9GenerationMinimum
  generationRetirementScan : L3R9FirstRetirement (generationName stamp) (S (generationBirthOrdinal stamp)) tape
  generationMinimumPacket : LocatedGeneratedOrchestration name key world error value nameEq tape
  0 generationMinimumPosition : locatedActionOrdinal (generatedOccurrence generationMinimumPacket) = retirementOrdinal generationRetirementScan
  0 generationMinimumKind : generatedRemoval generationMinimumPacket = False
  0 generationMinimumStamp : generatedCurrent generationMinimumPacket = stamp
