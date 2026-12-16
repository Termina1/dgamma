module DGamma.CP5L3R2SharedPresentEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5L3R1CurrentWithdrawal
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R1OuterEndpoint
import DGamma.CP5L3R1UnilateralPackets
import DGamma.CP5L3R2FirstSelectedPacket
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The additional domain condition is about original stamps, not inertness
||| or controls. It is demanded only when BOTH canonical omissions have
||| a physically PRESENT row on their own original endpoint.
public export
0 SharedPresentFirstSelection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) -> Type
SharedPresentFirstSelection {name} {key} {world} {error} {value} {nameEq} {leftFinal} {rightFinal}
  inputs leftCapital rightCapital =
  (actor : name) ->
  Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))) ->
  Elem (renameForward (expectedBridgeBijection inputs) actor)
    (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital))) ->
  (leftFiber, rightFiber : Fiber name key value world error) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} actor (registry leftFinal) = Just leftFiber ->
  lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} (renameForward (expectedBridgeBijection inputs) actor) (registry rightFinal) = Just rightFiber ->
  (((birth : Nat) -> Elem (MkRegistrationGeneration actor birth)
      (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule leftCapital))) ->
      Elem (MkRegistrationGeneration actor birth)
        (l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction leftCapital)))),
   ((birth : Nat) -> Elem (MkRegistrationGeneration (renameForward (expectedBridgeBijection inputs) actor) birth)
      (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule rightCapital))) ->
      Elem (MkRegistrationGeneration (renameForward (expectedBridgeBijection inputs) actor) birth)
        (l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction rightCapital)))))

||| All four *original* lookup cells at a shared withdrawn name. In the
||| both-present cell, each accepted scanner certifies its own discarded
||| stamp. First-step membership is used only there; absence elsewhere is
||| observed on the original endpoints, never inferred from canonical absence.
public export
0 l3r2SharedWithdrawalDisposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (0 uniqueLeft : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueRight : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 scanner : AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    left right inputs leftCapital rightCapital) ->
  (0 firstShared : SharedPresentFirstSelection inputs leftCapital rightCapital) ->
  (actor : name) ->
  (0 leftIn : Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
  (0 rightIn : Elem (renameForward (expectedBridgeBijection inputs) actor)
    (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor
l3r2SharedWithdrawalDisposition {name} {key} {world} {error} {value} nameEq keyEq protocol
  {leftFinal} {rightFinal} left right inputs leftCapital rightCapital uniqueLeft uniqueRight scanner
  firstShared actor leftIn rightIn =
    observe (endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule leftCapital)) actor leftIn)
      (endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule rightCapital))
        (renameForward (expectedBridgeBijection inputs) actor) rightIn)
  where
    0 missing : {leftRow, rightRow : Maybe (Fiber name key value world error)} ->
      leftRow = Nothing -> rightRow = Nothing -> MaybeFiberRelatedBy (expectedBridgeBijection inputs) leftRow rightRow
    missing Refl Refl = RenamedAbsent

    0 observe :
      WithdrawnNameResult nameEq actor leftFinal (canonicalFinal (canonicalSchedule leftCapital)) ->
      WithdrawnNameResult nameEq (renameForward (expectedBridgeBijection inputs) actor)
        rightFinal (canonicalFinal (canonicalSchedule rightCapital)) ->
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor
    observe (NameAlreadyAbsent leftAbsent _) (NameAlreadyAbsent rightAbsent _) =
      MkEndpointFiberRelatedModuloVestigial (Left (missing leftAbsent rightAbsent))
    observe (VestigialNameWithdrawn leftFiber leftFound _ _ _ _) (NameAlreadyAbsent rightAbsent _) =
      MkEndpointFiberRelatedModuloVestigial (Right (Left
        (l3r1PresentLeftAtMissingRight name key world error value nameEq keyEq left right inputs
          (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
          (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
          (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital)))
          actor leftFiber leftFound rightAbsent, rightAbsent)))
    observe (NameAlreadyAbsent leftAbsent _) (VestigialNameWithdrawn rightFiber rightFound _ _ _ _) =
      MkEndpointFiberRelatedModuloVestigial (Right (Right (Left
        (leftAbsent, l3r1PresentRightAtMissingLeft name key world error value nameEq keyEq left right inputs
          (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
          (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
          (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital)))
          actor rightFiber rightFound leftAbsent))))
    observe (VestigialNameWithdrawn leftFiber leftFound leftRetired leftInactive leftEmpty _)
      (VestigialNameWithdrawn rightFiber rightFound rightRetired rightInactive rightEmpty _) =
        case l3r1LeftPresentAtDiscardedBirth name key world error value nameEq keyEq protocol left right inputs
          leftCapital rightCapital scanner uniqueLeft actor leftIn leftFiber leftFound of
          (leftBirth ** (leftCurrent, leftDiscarded)) =>
            case l3r1RightPresentAtDiscardedBirth name key world error value nameEq keyEq protocol left right inputs
              leftCapital rightCapital scanner uniqueRight (renameForward (expectedBridgeBijection inputs) actor)
                rightIn rightFiber rightFound of
              (rightBirth ** (rightCurrent, rightDiscarded)) =>
                MkEndpointFiberRelatedModuloVestigial (Right (Right (Right
                  (l3r2FirstSelectedOriginalPacket nameEq keyEq protocol left leftCapital uniqueLeft actor leftIn
                    (fst (firstShared actor leftIn rightIn leftFiber rightFiber leftFound rightFound))
                    leftFiber leftFound leftRetired leftInactive leftEmpty
                    (MkRegistrationGeneration actor leftBirth) leftCurrent leftDiscarded,
                   l3r2FirstSelectedOriginalPacket nameEq keyEq protocol right rightCapital uniqueRight
                    (renameForward (expectedBridgeBijection inputs) actor) rightIn
                    (snd (firstShared actor leftIn rightIn leftFiber rightFiber leftFound rightFound))
                    rightFiber rightFound rightRetired rightInactive rightEmpty
                    (MkRegistrationGeneration (renameForward (expectedBridgeBijection inputs) actor) rightBirth)
                    rightCurrent rightDiscarded))))

||| Complete production endpoint equivalence through the original canonical
||| and replay chain, now permitting overlapping omissions. Only the shared
||| present ones require actual FIRST selection on their respective originals.
||| That branch uses the accepted scanner and both raw-insertion uniqueness
||| witnesses; the retained A9 historical match and replayedSpine are unused.
public export
0 l3r2FirstSelectedEndpoint :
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
  (0 firstShared : SharedPresentFirstSelection sameInputs leftCapital rightCapital) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq
    keyEq (generatedRegistrationTree sameInputs)
    (currentNameBijection (endpointRenaming sameInputs))
l3r2FirstSelectedEndpoint {name} {key} {world} {error} {value}
  nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
  leftUnique rightUnique leftRightGeneratedMatched scanner replayedLeftTrace replayedSpine
  replay replayedOccurrences bridge firstShared =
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
    choose actor (Yes leftIn) (Yes rightIn) =
      l3r2SharedWithdrawalDisposition nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
        leftUnique rightUnique scanner firstShared actor leftIn rightIn
    choose actor (Yes leftIn) (No rightOut) =
      fst (l3r1UnilateralEndpointDisposition {sameInputs} {leftCapital} {rightCapital} replay bridge actor) leftIn rightOut
    choose actor (No leftOut) (Yes rightIn) =
      snd (l3r1UnilateralEndpointDisposition {sameInputs} {leftCapital} {rightCapital} replay bridge actor) leftOut rightIn
    choose actor (No leftOut) (No rightOut) =
      MkEndpointFiberRelatedModuloVestigial (Left
        (l3r1OutsideBothControls {sameInputs} {leftCapital} {rightCapital} replay bridge actor leftOut rightOut))
