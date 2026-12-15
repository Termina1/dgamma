module DGamma.CP5L3R24A9EnsureLeftPeer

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

||| The converse direction uses A9 forward transport, still carrying both
||| the exact kind and the exact stamp of the occurrence on the other tape.
public export
0 l3r24A9EnsureLeftPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {leftEnd, rightEnd : RegistrationIndexState name} -> {lastR : Nat} ->
  {eventL, eventR : RegistrationEvent name key world error value} ->
  GeneratedOrchestrationMatched name key world error value nameEq left right mapping ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  GenerationTraceScan nameEq Z [] right lastR (indexedLiveGenerations rightEnd) ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations rightEnd) = Just stamp ->
  eventChildGeneration eventR = stamp ->
  (matched : L3R22SurvivingMatch nameEq mapping left right eventL eventR) ->
  L3R23PeerResidence nameEq leftEnd (cutL matched) -> L3R24ResidentPeer nameEq finalL leftEnd eventL
l3r24A9EnsureLeftPeer _ _ _ _ _ _ _ _ (Left resident) = resident
l3r24A9EnsureLeftPeer {mapping}
  a9 alignedL scannedR child stamp found sourceStamp matched (Right removed) =
    case l3r24RetainedRemovePacket alignedL (cutL matched) removed of
      (source ** (isRemove, sourceIsPeer, _, _, _)) => void
        (l3r24LiveRejectsMappedRemoval scannedR child stamp found (generatedForward a9 source)
          (trans (generatedForwardKind a9 source) isRemove)
          (trans (sym (generatedForwardGeneration a9 source))
            (trans (cong (generationForward mapping) sourceIsPeer)
              (trans (matchedChildGeneration (retainedMatch matched)) sourceStamp))))
