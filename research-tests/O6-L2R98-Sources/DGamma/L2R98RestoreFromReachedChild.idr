module DGamma.L2R98RestoreFromReachedChild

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
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97NativeFinishAt
import DGamma.L2R97ReachedNativeControls
import DGamma.L2R97ReachedNativeFinish
import DGamma.L2R97RestoreNativeControls
import DGamma.L2R98LifecycleTailAfterControls
import DGamma.L2R98ReachedNativeLifecycleTail
import DGamma.L2R98RestoreNativeLifecycleTail

%default total
%unbound_implicits off

||| Run the R97 Begin→Finish consumer once on the explicitly supplied
||| reached Child5 frame. Its returned Finish state and original tail
||| feed Retire→Remove without any independently supplied intermediate.
export
restoreFromReachedChild : (0 previousName : DecEq Nat) -> (0 previousKey : DecEq Bool) ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) a} ->
  (spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (0 frame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) a current) ->
  (0 valid : registryWellFormed @{previousName} @{previousKey} current = True) ->
  (0 absentLate : lookupFiber @{sn} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    root (registry z) = Nothing) ->
  (controls : ReachedNativeControls sn sk root moving child spine current ** LifecycleTailAfterControls controls)
restoreFromReachedChild previousName previousKey {moving} {child} spine current notOwner notChild frame valid absentLate =
  case restoreNativeControls previousName previousKey {moving} {child} spine current notOwner notChild frame valid absentLate of
    controls@(NativeControlsReached _ _ _ _ _ _ (NativeFinishReached finishEdge _ _ tail next finished)) =>
      (controls ** restoreNativeLifecycleTail (fst (packetEdgeDictionaries finishEdge)) (snd (packetEdgeDictionaries finishEdge))
        {moving} {child} tail next finished)
