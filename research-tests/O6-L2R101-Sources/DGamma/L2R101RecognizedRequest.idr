module DGamma.L2R101RecognizedRequest

import DGamma.Calculus
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketSlot
import DGamma.L2R100RecognizedControlLabel

%default total
%unbound_implicits off

||| One original slot supplies its own action and tag. At ChildBirth only
||| the tag is read here; the action's actual payload is not replaced.
export
0 recognizedRequest : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 slot : PacketSlot} ->
  (edge : Transition a b) -> (0 evidence : PacketEdge slot edge) ->
  (transitionAction edge, transitionTag edge) =
    ((case slot of
      ChildBirth => transitionAction edge
      OwnerBegin => LBegin 2
      OwnerFinish => LAdvance 2
      ChildRetire => ORetire 5
      ChildRemove => ORemove 5), packetExpectedTag slot)
recognizedRequest {slot = ChildBirth} edge (SeenPacketEdge _ _ tag) = cong (transitionAction edge,) tag
recognizedRequest {slot = OwnerBegin} edge (SeenPacketEdge label _ tag) =
  cong2 (,) (recognizedControlLabel {slot = OwnerBegin} {action = transitionAction edge} label) tag
recognizedRequest {slot = OwnerFinish} edge (SeenPacketEdge label _ tag) =
  cong2 (,) (recognizedControlLabel {slot = OwnerFinish} {action = transitionAction edge} label) tag
recognizedRequest {slot = ChildRetire} edge (SeenPacketEdge label _ tag) =
  cong2 (,) (recognizedControlLabel {slot = ChildRetire} {action = transitionAction edge} label) tag
recognizedRequest {slot = ChildRemove} edge (SeenPacketEdge label _ tag) =
  cong2 (,) (recognizedControlLabel {slot = ChildRemove} {action = transitionAction edge} label) tag
