module DGamma.CP5L3R24A9EnsureRightPeer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23PeerResidence
import DGamma.CP5L3R24LiveRejectsMappedRemoval
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R24RetainedRemovePacket
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A retained right peer of a live left stamp must be resident under A9.
||| If removed, the actual right occurrence transports back with both its
||| removal kind and its stamp preserved by the stated A9 equations.
public export
0 l3r24A9EnsureRightPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {leftEnd, rightEnd : RegistrationIndexState name} -> {lastL : Nat} ->
  {eventL, eventR : RegistrationEvent name key world error value} ->
  GeneratedOrchestrationMatched name key world error value nameEq left right mapping ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  GenerationTraceScan nameEq Z [] left lastL (indexedLiveGenerations leftEnd) ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations leftEnd) = Just stamp ->
  eventChildGeneration eventL = stamp ->
  (matched : L3R22SurvivingMatch nameEq mapping left right eventL eventR) ->
  L3R23PeerResidence nameEq rightEnd (cutR matched) -> L3R24ResidentPeer nameEq finalR rightEnd eventR
l3r24A9EnsureRightPeer _ _ _ _ _ _ _ _ (Left resident) = resident
l3r24A9EnsureRightPeer {mapping} {eventL}
  a9 alignedR scannedL child stamp found sourceStamp matched (Right removed) =
    case l3r24RetainedRemovePacket alignedR (cutR matched) removed of
      (source ** (isRemove, sourceIsPeer, _, _, _)) => void
        (l3r24LiveRejectsMappedRemoval scannedL child stamp found (generatedBackward a9 source)
          (trans (generatedBackwardKind a9 source) isRemove)
          (trans (sym (generatedBackwardGeneration a9 source))
            (trans (cong (generationBackward mapping) sourceIsPeer)
              (trans (cong (generationBackward mapping) (sym (matchedChildGeneration (retainedMatch matched))))
                (trans (generationLeftInverse mapping (eventChildGeneration eventL)) sourceStamp)))))
