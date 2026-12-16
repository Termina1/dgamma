module DGamma.L2R95PacketEdgeForeign

import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketEdge

%default total
%unbound_implicits off

||| Use the two separate name exclusions only on their own recognized
||| action forms. The original edge is not replaced with a canned action.
export
0 packetEdgeForeign : (root : Nat) -> (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 slot : PacketSlot} ->
  (edge : Transition a b) -> (0 seen : PacketEdge slot edge) -> Not (root = actionOwner (transitionAction edge))
packetEdgeForeign root notOwner notChild edge (SeenPacketEdge form _ _) = useForm form
  where
    0 useForm : {0 which : PacketSlot} -> {0 op : Action Nat Bool (\_ => Unit) Unit String} ->
      (0 form : PacketActionForm which op) -> Not (root = actionOwner op)
    useForm ChildForm = notChild
    useForm BeginForm = notOwner
    useForm FinishForm = notOwner
    useForm RetireForm = notChild
    useForm RemoveForm = notChild
