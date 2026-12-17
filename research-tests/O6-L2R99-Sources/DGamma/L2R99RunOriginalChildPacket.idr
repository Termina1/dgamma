module DGamma.L2R99RunOriginalChildPacket

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R90ChildRootFrame
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95NativeCheckedTargetValid
import DGamma.L2R95NativeLateRootAbsent
import DGamma.L2R95NativeLookupObservation
import DGamma.L2R97ReachedNativeControls
import DGamma.L2R97RunActualChild
import DGamma.L2R98CompareActualLateRoot
import DGamma.L2R98LifecycleTailAfterControls
import DGamma.L2R98NativeEndAfterControls
import DGamma.L2R98RestoreFromReachedChild
import DGamma.L2R98RootOnlyFrame
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R99RelocatedNativePacket

%default total
%unbound_implicits off

||| One reached Child, then one actual Begin/Finish and Retire/Remove run
||| on that Child target. Open R98's two stages here to keep the controls
||| and lifecycle result that its endpoint-only consumer discards.
export
runOriginalChildPacket : (en : DecEq Nat) -> (ek : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {root : Nat} ->
  {moving : Component Bool (\_ => Unit) Unit String} ->
  {0 a, b, z, late : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions b z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) b} ->
  (original : Transition a b) -> (observation : OriginalChildObservation original) ->
  (spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming) ->
  (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 earlyChecked : checkedApplyAction @{en} @{ek} (OInsert root Root moving) a = Just (OInsertTag, early)) ->
  (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (lateEdge : Transition z late) -> (0 lateAction : transitionAction lateEdge = OInsert root Root moving) ->
  RelocatedNativePacket en ek sn sk root moving original observation spine early lateEdge
runOriginalChildPacket en ek {sn} {sk} {root} {moving} {a} {b} {z} {late}
    original observation spine early earlyChecked notOwner notChild lateEdge lateAction =
  case runActualChild en ek (fst (packetEdgeDictionaries original)) (snd (packetEdgeDictionaries original))
      root moving (observedChild observation) a b early notChild notOwner
      (originalChildPayload observation) (originalChildChecked observation) earlyChecked of
    Element childTarget auth =>
      case restoreFromReachedChild (fst (packetEdgeDictionaries original)) (snd (packetEdgeDictionaries original))
          {sn} {sk} {root} {moving} {child = observedChild observation} spine childTarget notOwner notChild
          (fst (snd auth)) (snd (snd auth)) absentAtLate of
        (controls ** lifecycle) =>
          NativePacketRelocated en ek original observation spine early earlyChecked lateEdge lateAction childTarget
            (fst auth) (fst (snd auth)) (snd (snd auth)) controls lifecycle
            (compareObserved (nativeEndAfterControls (fst (packetEdgeDictionaries lateEdge))
              (snd (packetEdgeDictionaries lateEdge)) controls lifecycle))
            (nativeCheckedTargetValid (fst (packetEdgeDictionaries lateEdge)) (snd (packetEdgeDictionaries lateEdge)) lateEdge)
  where
    0 absentAtLate : lookupFiber @{sn} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      root (registry z) = Nothing
    absentAtLate = trans (nativeLookupObservation sn (fst (packetEdgeDictionaries lateEdge)) root z)
      (nativeLateRootAbsent root moving lateEdge lateAction)

    0 compareObserved : (0 readback : Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
      (RootOnlyFrame root moving z next,
       registryWellFormed @{fst (packetEdgeDictionaries lateEdge)} @{snd (packetEdgeDictionaries lateEdge)} next = True))) ->
      runtimeSnapshot (Subset.fst readback) = runtimeSnapshot late
    compareObserved readback = compareActualLateRoot root moving lateEdge lateAction
      (Subset.fst readback) (fst (Subset.snd readback))
