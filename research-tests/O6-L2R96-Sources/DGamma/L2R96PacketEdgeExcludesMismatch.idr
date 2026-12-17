module DGamma.L2R96PacketEdgeExcludesMismatch

import Data.List
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketPayload
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93ChildPayloadFailure
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeFailure

%default total
%unbound_implicits off

||| Action, tag and payload refusals are separate observations. A payload
||| refusal is contradictory only for the component on the same action.
export
0 packetEdgeExcludesMismatch :
  {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 slot : PacketSlot} ->
  {0 edge : Transition a b} -> (0 seen : PacketEdge slot edge) ->
  (0 failure : PacketEdgeFailure slot edge) -> Void
packetEdgeExcludesMismatch (SeenPacketEdge form payload tag) (WrongPacketAction other) = other form
packetEdgeExcludesMismatch (SeenPacketEdge form payload tag) (WrongPacketTag other) = other tag
packetEdgeExcludesMismatch (SeenPacketEdge form payload tag) (WrongChildPayload action refusal) =
  rejectPayload form payload action refusal
  where
    0 rejectPayload : {0 move : Action Nat Bool (\_ => Unit) Unit String} ->
      {0 child : Component Bool (\_ => Unit) Unit String} ->
      (0 accepted : PacketActionForm ChildBirth move) -> (0 dataSeen : PacketPayload accepted) ->
      (0 exact : move = OInsert 5 (ChildOf 2) child) -> (0 opposed : ChildPayloadFailure child) -> Void
    rejectPayload ChildForm dataSeen Refl (NonemptyDependencies other) = other (noChildDependencies dataSeen)
    rejectPayload ChildForm dataSeen Refl (NonemptyDeclarations other) = other (noChildDeclarations dataSeen)
    rejectPayload ChildForm dataSeen Refl (NonemptyProgram other) = other (noChildProgram dataSeen)
