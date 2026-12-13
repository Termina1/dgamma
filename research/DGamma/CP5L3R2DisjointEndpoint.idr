module DGamma.CP5L3R2DisjointEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R1OuterEndpoint
import DGamma.CP5L3R1UnilateralPackets
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Complete original endpoint relation when the actual two raw withdrawal
||| lists are disjoint along the accepted endpoint map. Either list may be
||| nonempty. The shared-withdrawal branch is excluded by disjointness, not
||| by an assumption about endpoint controls. The original interface retains
||| the scanner, the A9 historical match, both raw-insertion uniqueness
||| witnesses, and replayedSpine. This proof uses none of those arguments.
public export
0 l3r2DisjointEndpoint :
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
  (0 scanner : AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital) ->
  (replayedLeftTrace : Transitions initial replayedLeftFinal) ->
  (0 replayedSpine : RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) replayedLeftTrace) ->
  (replay : RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) replayedLeftFinal) ->
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital))
      replayedLeftTrace) ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital replayedLeftTrace
      replayedOccurrences rightCapital) ->
  (0 disjoint : (actor : name) ->
    Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))) ->
    Elem (renameForward (expectedBridgeBijection sameInputs) actor)
      (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital))) -> Void) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq
    keyEq (generatedRegistrationTree sameInputs)
    (currentNameBijection (endpointRenaming sameInputs))
l3r2DisjointEndpoint {name} {key} {world} {error} {value}
  nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
  leftUnique rightUnique leftRightGeneratedMatched scanner replayedLeftTrace replayedSpine
  replay replayedOccurrences bridge disjoint =
    MkSystemEquivalentByRenamingModuloVestigial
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
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) actor
    choose actor (Yes leftIn) (Yes rightIn) = void (disjoint actor leftIn rightIn)
    choose actor (Yes leftIn) (No rightOut) =
      fst (l3r1UnilateralEndpointDisposition {sameInputs} {leftCapital} {rightCapital} replay bridge actor) leftIn rightOut
    choose actor (No leftOut) (Yes rightIn) =
      snd (l3r1UnilateralEndpointDisposition {sameInputs} {leftCapital} {rightCapital} replay bridge actor) leftOut rightIn
    choose actor (No leftOut) (No rightOut) =
      MkEndpointFiberRelatedModuloVestigial (Left
        (l3r1OutsideBothControls {sameInputs} {leftCapital} {rightCapital} replay bridge actor leftOut rightOut))
