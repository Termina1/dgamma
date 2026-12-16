module DGamma.L2R93ReadPacketEdge

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93DecPacketActionForm
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93DecPacketRule
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93ChildPayloadFailure
import DGamma.L2R93ReadChildPayload
import DGamma.L2R93PacketPayload
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeFailure

%default total
%unbound_implicits off

||| No rule fires here: only read the action, tag and child lists off Fired.
export
readPacketEdge : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (slot : PacketSlot) -> (edge : Transition a b) -> Either (PacketEdgeFailure slot edge) (PacketEdge slot edge)
readPacketEdge {a} {b} slot (Fired ne ke op tag checked) =
  case decPacketActionForm slot op of
    No other => Left (WrongPacketAction other)
    Yes form => case decPacketRule tag (packetExpectedTag slot) of
      No other => Left (WrongPacketTag other)
      Yes exact => checkPayload slot op form exact checked
  where
    checkPayload : (at : PacketSlot) -> (action : Action Nat Bool (\_ => Unit) Unit String) ->
      (form : PacketActionForm at action) -> (0 sameRule : tag = packetExpectedTag at) ->
      (0 ran : checkedApplyAction @{ne} @{ke} action a = Just (tag, b)) ->
      Either (PacketEdgeFailure at (Fired {before = a} {afterState = b} ne ke action tag ran))
        (PacketEdge at (Fired {before = a} {afterState = b} ne ke action tag ran))
    checkPayload ChildBirth (OInsert 5 (ChildOf 2) child) ChildForm sameRule ran =
      case readChildPayload child of
        Left mismatch => Left (WrongChildPayload Refl mismatch)
        Right compiled => Right (SeenPacketEdge ChildForm compiled sameRule)
    checkPayload OwnerBegin _ BeginForm sameRule ran = Right (SeenPacketEdge BeginForm () sameRule)
    checkPayload OwnerFinish _ FinishForm sameRule ran = Right (SeenPacketEdge FinishForm () sameRule)
    checkPayload ChildRetire _ RetireForm sameRule ran = Right (SeenPacketEdge RetireForm () sameRule)
    checkPayload ChildRemove _ RemoveForm sameRule ran = Right (SeenPacketEdge RemoveForm () sameRule)
