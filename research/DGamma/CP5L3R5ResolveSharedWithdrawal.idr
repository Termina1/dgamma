module DGamma.CP5L3R5ResolveSharedWithdrawal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R1CurrentWithdrawal
import DGamma.CP5L3R4SharedPresentPackets
import DGamma.CP5L3R5OriginalControlCase
import DGamma.CP5L3R5ResolveObservedChild
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect both actual originals at a shared withdrawn coordinate. Ordinary
||| absence and one-sided packets use the existing original producers. Only
||| the both-present branch invokes the new fixed-parent/catalog classifier.
export
0 l3r5ResolveSharedWithdrawal :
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
  (actor : name) ->
  (0 leftIn : Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
  (0 rightIn : Elem (renameForward (expectedBridgeBijection inputs) actor)
    (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
  L3R5OriginalControlCase name key world error value nameEq keyEq inputs leftCapital rightCapital actor
l3r5ResolveSharedWithdrawal {name} {key} {world} {error} {value} nameEq keyEq protocol
  {leftFinal} {rightFinal} left right inputs leftCapital rightCapital uniqueLeft uniqueRight scanner
  actor leftIn rightIn =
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
      L3R5OriginalControlCase name key world error value nameEq keyEq inputs leftCapital rightCapital actor
    observe (NameAlreadyAbsent leftAbsent _) (NameAlreadyAbsent rightAbsent _) =
      L3R5ControlRelated (MkEndpointFiberRelatedModuloVestigial (Left (missing leftAbsent rightAbsent)))
    observe (VestigialNameWithdrawn leftFiber leftFound _ _ _ _) (NameAlreadyAbsent rightAbsent _) =
      L3R5ControlRelated (MkEndpointFiberRelatedModuloVestigial (Right (Left
        (l3r1PresentLeftAtMissingRight name key world error value nameEq keyEq left right inputs
          (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
          (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
          (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital)))
          actor leftFiber leftFound rightAbsent, rightAbsent))))
    observe (NameAlreadyAbsent leftAbsent _) (VestigialNameWithdrawn rightFiber rightFound _ _ _ _) =
      L3R5ControlRelated (MkEndpointFiberRelatedModuloVestigial (Right (Right (Left
        (leftAbsent, l3r1PresentRightAtMissingLeft name key world error value nameEq keyEq left right inputs
          (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
          (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
          (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital)))
          actor rightFiber rightFound leftAbsent)))))
    observe (VestigialNameWithdrawn leftFiber leftFound _ _ _ _)
      (VestigialNameWithdrawn rightFiber rightFound _ _ _ _) =
        case l3r4SharedPresentPackets nameEq keyEq protocol left right inputs leftCapital rightCapital
          uniqueLeft uniqueRight scanner actor leftIn rightIn leftFiber rightFiber leftFound rightFound of
          Left complete => L3R5ControlRelated complete
          Right child => l3r5ResolveObservedChild nameEq keyEq protocol left right inputs leftCapital rightCapital
            uniqueLeft uniqueRight scanner actor leftIn rightIn leftFiber rightFiber leftFound rightFound child
