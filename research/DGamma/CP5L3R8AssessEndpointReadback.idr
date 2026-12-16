module DGamma.CP5L3R8AssessEndpointReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R4OriginalEndpointReadback
import DGamma.CP5L3R8AssembleFiniteEndpoint
import DGamma.CP5L3R8AssessBlockedRow
import DGamma.CP5L3R8CollectEndpointRows
import DGamma.CP5L3R8EndpointRoster
import DGamma.CP5L3R8OpenBlockedRow
import DGamma.CP5L3R8OriginalEndpointAssessment
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Exhaust the finite roster of both ORIGINAL registries. A successful
||| roster produces the whole fixed-map target; no missing-name or
||| all-name transport assumption is supplied by the caller.
export
0 l3r8AssessEndpointReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  OriginalEndpointReadback name key world error value nameEq keyEq inputs leftCapital rightCapital ->
  L3R8OriginalEndpointAssessment name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched
l3r8AssessEndpointReadback {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
  {leftFinal} {rightFinal} {inputs} {leftCapital} {rightCapital} uniqueL uniqueR matched readback =
  case l3r8CollectEndpointRows (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal) choose of
    Left allRows => MkL3R8OriginalEndpointAssessment readback (Left (l3r8AssembleFiniteEndpoint readback allRows))
    Right remains => MkL3R8OriginalEndpointAssessment readback (Right remains)
  where
    0 choose : (actor : name) ->
      Either
        (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
        (Either
          (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
            (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
          (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor **
            L3R8OpenBlockedRow name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell))
    choose actor = case readbackControls readback actor of
      Left regular => Left regular
      Right cell => case l3r8AssessBlockedRow uniqueL uniqueR matched cell of
        Left regular => Left regular
        Right (Left conflict) => Right (Left conflict)
        Right (Right unresolved) => Right (Right (cell ** unresolved))
