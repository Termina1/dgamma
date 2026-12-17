module DGamma.CP5L3R27ForwardClosingPeer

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
import DGamma.CP5L3R27ForwardPeerStamp
import DGamma.CP5L3R27PeerStamp
import DGamma.CP5L3R27ReadFinalRoot
import DGamma.CP5L3R27ReadForwardOrdinary
import DGamma.CP5L3R27RejectForwardRetainedPeer
import DGamma.CP5L3R27RejectMixedParents
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity, not a selector: in any supplied chosen result a
||| non-vestigial left closing row has an actual ordinary closing peer.
||| A9 is used to discharge only the reverse retained-residency branch.
public export
0 l3r27ForwardClosingPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) -> (actor : name) ->
  (row : L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL actor) ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor finalL) ->
  (other : L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR (renameForward (chosen result) actor) **
    FiberRelatedBy (chosen result) (cell row) (cell other))
l3r27ForwardClosingPeer inputs a9 alignedL alignedR result actor row rejects =
  case l3r27ReadForwardOrdinary row rejects (controlsModuloVestigial (chosenEndpoint result) actor) of
    (peer ** (found, ordinary)) => case l3r27ForwardPeerStamp inputs result actor row rejects of
      L3R27ScopeClosing other => (other ** replace {p = FiberRelatedBy (chosen result) (cell row)}
        (justInjective (trans (sym found) (present other))) ordinary)
      L3R27ScopeMapped _ stamp _ current =>
        case snd (l3r25ResolveO21StaticQueries inputs a9 alignedL alignedR) (renameForward (chosen result) actor) stamp current of
          L3R23LiveRoot birth external =>
            case l3r27ReadFinalRoot (nativeRight (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))))
              alignedR birth external current of
                (root ** (rootFound, rooted)) => void (l3r27RejectMixedParents ordinary
                  (Left (generated row, trans (cong fiberParent (justInjective (trans (sym found) rootFound))) rooted)))
          L3R23LiveClosing birth _ closing =>
            case l3r26ClosingRowFromCut (nativeRight (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))))
              alignedR birth closing current of
                (other ** _) => (other ** replace {p = FiberRelatedBy (chosen result) (cell row)}
                  (justInjective (trans (sym found) (present other))) ordinary)
          L3R23LiveRetained _ eventR memberR _ _ _ _ exact (eventL ** _ ** (memberL, livingL, fixedBack, _, _)) =>
            void (l3r27RejectForwardRetainedPeer inputs result actor eventR eventL memberR memberL
              (trans current (cong Just (sym exact))) fixedBack livingL row)
