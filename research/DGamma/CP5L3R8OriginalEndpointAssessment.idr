module DGamma.CP5L3R8OriginalEndpointAssessment

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R4OriginalEndpointReadback
import DGamma.CP5L3R8EndpointRoster
import DGamma.CP5L3R8OpenBlockedRow
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Assessment of the exact fixed-map original target. The positive branch
||| is the exact O21 conclusion; the negative is about this particular
||| original input and map only. An unresolved row supplies neither.
public export
record L3R8OriginalEndpointAssessment
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  {left : Transitions initial leftFinal} {right : Transitions initial rightFinal}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right)
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) where
  constructor MkL3R8OriginalEndpointAssessment
  0 originalReadback : OriginalEndpointReadback name key world error value nameEq keyEq inputs leftCapital rightCapital
  0 originalVerdict : Either
    (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs))
    (Either
      (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
      (actor : name **
        ( Elem actor (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal),
          (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor **
            L3R8OpenBlockedRow name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell))))
