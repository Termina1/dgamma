module DGamma.L2R100FlattenNativeReadbacks

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97NativeFinishAt
import DGamma.L2R97ReachedNativeControls
import DGamma.L2R97ReachedNativeFinish
import DGamma.L2R98LifecycleTailAfterControls
import DGamma.L2R98NativeRemoveAt
import DGamma.L2R98NativeRetireAt
import DGamma.L2R98ReachedNativeLifecycleTail
import DGamma.L2R98ReachedNativeRemove
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R99RelocatedNativePacket
import DGamma.L2R100PacketReadbackCells

%default total
%unbound_implicits off

||| Expose the six literal readback cells on the R99 path. This step
||| does not recognize labels again, classify externality, or build a tape.
export
flattenNativeReadbacks : {0 en : DecEq Nat} -> {0 ek : DecEq Bool} ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {root : Nat} ->
  {moving : Component Bool (\_ => Unit) Unit String} ->
  {0 a, b, z, late, early : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions b z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) b} ->
  {0 original : Transition a b} -> {0 observation : OriginalChildObservation original} ->
  {0 spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming} -> {0 lateEdge : Transition z late} ->
  RelocatedNativePacket en ek sn sk root moving original observation spine early lateEdge ->
  PacketReadbackCells root moving (observedChild observation) (MoreTransitions original tape) lateEdge
flattenNativeReadbacks {root} {moving} {a} {b} {z} {late} (NativePacketRelocated en ek original seen _ early earlyCheck lateEdge lateLabel
    childTarget childCheck _ _ controls lifecycle _ _) =
  case controls of
    NativeControlsReached {b = oldOpened} beginEdge beginSeen _ _ opened begin
        (NativeFinishReached {b = oldFinished} finishEdge finishSeen _ _ finished finish) =>
      case lifecycle of
        NativeLifecycleTailReached {b = oldRetired} retireEdge retireSeen _ _ retired retire
            (NativeRemoveReached removeEdge removeSeen _ removed remove) =>
          LinkedReadbackCells en ek {root} {moving} {openedOwnerRow = openedOwner begin}
            original seen beginEdge finishEdge retireEdge removeEdge lateEdge lateLabel
            beginSeen finishSeen retireSeen removeSeen early childTarget opened finished retired removed
            earlyCheck childCheck begin finish retire remove
