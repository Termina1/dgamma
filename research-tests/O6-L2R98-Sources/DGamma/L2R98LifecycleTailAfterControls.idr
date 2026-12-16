module DGamma.L2R98LifecycleTailAfterControls

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97ReachedNativeControls
import DGamma.L2R97ReachedNativeFinish
import DGamma.L2R98ReachedNativeLifecycleTail

%default total
%unbound_implicits off

||| The continuation type is determined by the actual R97 controls
||| result. Its Retire spine and source are the returned Finish tail
||| and Finish target, not caller-provided replacements.
public export
0 LifecycleTailAfterControls : {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {0 root : Nat} ->
  {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z, current : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) a} ->
  {0 spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming} ->
  (0 controls : ReachedNativeControls sn sk root moving child spine current) -> Type
LifecycleTailAfterControls {sn} {sk} {root} {moving} {child}
    (NativeControlsReached _ _ _ _ _ _ (NativeFinishReached _ _ _ tail next _)) =
  ReachedNativeLifecycleTail sn sk root moving child tail next
