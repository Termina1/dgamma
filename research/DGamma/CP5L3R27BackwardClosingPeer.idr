module DGamma.CP5L3R27BackwardClosingPeer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R25FinalRetainedPair
import DGamma.CP5L3R25ResolveO21StaticQueries
import DGamma.CP5L3R25StaticRetainedQueries
import DGamma.CP5L3R26ClosingRowFromCut
import DGamma.CP5L3R27BackwardPeerStamp
import DGamma.CP5L3R27PeerStamp
import DGamma.CP5L3R27ReadBackwardOrdinary
import DGamma.CP5L3R27ReadFinalRoot
import DGamma.CP5L3R27RejectBackwardRetainedPeer
import DGamma.CP5L3R27RejectMixedParents
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity at a right closing row, using the chosen preimage and
||| checking the actual stored (left-to-right) control relation there.
public export
0 l3r27BackwardClosingPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) -> (actor : name) ->
  (row : L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR actor) ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor finalR) ->
  (other : L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL (renameBackward (chosen result) actor) **
    FiberRelatedBy (chosen result) (cell other) (cell row))
l3r27BackwardClosingPeer inputs a9 alignedL alignedR result actor row rejects =
  case l3r27ReadBackwardOrdinary actor row rejects
    (controlsModuloVestigial (chosenEndpoint result) (renameBackward (chosen result) actor)) of
      (peer ** (found, ordinary)) => case l3r27BackwardPeerStamp inputs result actor row rejects of
        L3R27ScopeClosing other => (other ** replace {p = \seen => FiberRelatedBy (chosen result) seen (cell row)}
          (justInjective (trans (sym found) (present other))) ordinary)
        L3R27ScopeMapped _ stamp _ current =>
          case fst (l3r25ResolveO21StaticQueries inputs a9 alignedL alignedR) (renameBackward (chosen result) actor) stamp current of
            L3R23LiveRoot birth external =>
              case l3r27ReadFinalRoot (nativeLeft (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))))
                alignedL birth external current of
                  (root ** (rootFound, rooted)) => void (l3r27RejectMixedParents ordinary
                    (Right (trans (cong fiberParent (justInjective (trans (sym found) rootFound))) rooted, generated row)))
            L3R23LiveClosing birth _ closing =>
              case l3r26ClosingRowFromCut (nativeLeft (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))))
                alignedL birth closing current of
                  (other ** _) => (other ** replace {p = \seen => FiberRelatedBy (chosen result) seen (cell row)}
                    (justInjective (trans (sym found) (present other))) ordinary)
            L3R23LiveRetained _ eventL memberL _ _ _ _ exact (eventR ** _ ** (memberR, livingR, fixedFwd, _, _)) =>
              void (l3r27RejectBackwardRetainedPeer inputs result actor eventL eventR memberL memberR
                (trans current (cong Just (sym exact))) fixedFwd livingR row)
