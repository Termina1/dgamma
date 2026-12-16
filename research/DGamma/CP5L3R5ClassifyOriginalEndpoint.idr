module DGamma.CP5L3R5ClassifyOriginalEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R1OuterEndpoint
import DGamma.CP5L3R1UnilateralPackets
import DGamma.CP5L3R5OriginalControlCase
import DGamma.CP5L3R5OriginalReadback
import DGamma.CP5L3R5ResolveSharedWithdrawal
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the complete original O21 arguments at the fixed accepted bijection.
||| World, table and every resolved control cell are exact. The new shared
||| path classifies actual blockers, distinguishing obstruction from residue.
||| A9 and the replay spine are retained in the interface but unused here.
export
0 l3r5ClassifyOriginalEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal, replayedLeftFinal :
    SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  (scanner : AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital) ->
  (replayedLeftTrace : Transitions initial replayedLeftFinal) ->
  (replayedSpine : RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) replayedLeftTrace) ->
  (replay : RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) replayedLeftFinal) ->
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital))
      replayedLeftTrace) ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital replayedLeftTrace
      replayedOccurrences rightCapital) ->
  L3R5OriginalReadback name key world error value nameEq keyEq sameInputs leftCapital rightCapital
l3r5ClassifyOriginalEndpoint {name} {key} {world} {error} {value}
  nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
  leftUnique rightUnique leftRightGeneratedMatched scanner replayedLeftTrace replayedSpine
  replay replayedOccurrences bridge =
    MkL3R5OriginalReadback
      (l3r1OuterAmbient {name} {key} {world} {error} {value} {sameInputs} {leftCapital} {rightCapital} replay bridge)
      (l3r1OuterTableLookup {name} {key} {world} {error} {value} {sameInputs} {leftCapital} {rightCapital} replay bridge)
      (\actor => choose actor
        (isElem @{nameEq} actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))))
        (isElem @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor)
          (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))))
  where
    0 choose : (actor : name) ->
      Dec (Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
      Dec (Elem (renameForward (expectedBridgeBijection sameInputs) actor)
        (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
      L3R5OriginalControlCase name key world error value nameEq keyEq sameInputs leftCapital rightCapital actor
    choose actor (Yes leftIn) (Yes rightIn) =
      l3r5ResolveSharedWithdrawal nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
        leftUnique rightUnique scanner actor leftIn rightIn
    choose actor (Yes leftIn) (No rightOut) =
      L3R5ControlRelated (fst (l3r1UnilateralEndpointDisposition {sameInputs} {leftCapital} {rightCapital} replay bridge actor) leftIn rightOut)
    choose actor (No leftOut) (Yes rightIn) =
      L3R5ControlRelated (snd (l3r1UnilateralEndpointDisposition {sameInputs} {leftCapital} {rightCapital} replay bridge actor) leftOut rightIn)
    choose actor (No leftOut) (No rightOut) =
      L3R5ControlRelated (MkEndpointFiberRelatedModuloVestigial (Left
        (l3r1OutsideBothControls {sameInputs} {leftCapital} {rightCapital} replay bridge actor leftOut rightOut)))
