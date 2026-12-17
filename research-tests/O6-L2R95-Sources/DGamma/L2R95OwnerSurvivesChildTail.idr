module DGamma.L2R95OwnerSurvivesChildTail

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketEdge
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95NativeForeignEdge

%default total
%unbound_implicits off

||| Only the two child-owned slots follow Finish in this spine. The same
||| Owner2 row survives both original edges under the observation decision.
export
0 ownerSurvivesChildTail : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 input : SlotInput ne (Just ChildRetire) a} -> (0 spine : SlotScanSpine ne ke moving (Just ChildRetire) trail input) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String) -> (0 atFinish : lookupFiber @{ne} 2 (registry a) = Just row) ->
  lookupFiber @{ne} 2 (registry z) = Just row
ownerSurvivesChildTail ne ke moving (SlotScanStep retire retired _ (SlotScanStep remove removed _ SlotScanEnd)) row atFinish =
  trans (nativeForeignEdge ne 2 remove (foreignRemove remove removed))
    (trans (nativeForeignEdge ne 2 retire (foreignRetire retire retired)) atFinish)
  where
    0 foreignRetire : {0 l, r : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (edge : Transition l r) -> (0 seen : PacketEdge ChildRetire edge) -> Not (the Nat 2 = actionOwner (transitionAction edge))
    foreignRetire edge (SeenPacketEdge form _ _) = useForm form
      where
        0 useForm : {0 op : Action Nat Bool (\_ => Unit) Unit String} ->
          (0 form : PacketActionForm ChildRetire op) -> Not (the Nat 2 = actionOwner op)
        useForm RetireForm same = case same of Refl impossible

    0 foreignRemove : {0 l, r : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (edge : Transition l r) -> (0 seen : PacketEdge ChildRemove edge) -> Not (the Nat 2 = actionOwner (transitionAction edge))
    foreignRemove edge (SeenPacketEdge form _ _) = useForm form
      where
        0 useForm : {0 op : Action Nat Bool (\_ => Unit) Unit String} ->
          (0 form : PacketActionForm ChildRemove op) -> Not (the Nat 2 = actionOwner op)
        useForm RemoveForm same = case same of Refl impossible
