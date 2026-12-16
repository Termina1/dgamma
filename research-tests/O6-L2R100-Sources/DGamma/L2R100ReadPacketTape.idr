module DGamma.L2R100ReadPacketTape

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R75NativeRequests
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97NativeFinishAt
import DGamma.L2R97ReachedNativeControls
import DGamma.L2R97ReachedNativeFinish
import DGamma.L2R98CompareActualLateRoot
import DGamma.L2R98LifecycleTailAfterControls
import DGamma.L2R98NativeRemoveAt
import DGamma.L2R98NativeRetireAt
import DGamma.L2R98ReachedNativeLifecycleTail
import DGamma.L2R98ReachedNativeRemove
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R99RelocatedNativePacket
import DGamma.L2R100NativePacketTape

%default total
%unbound_implicits off

||| Reify the six checked equations retained by R99 as an executable
||| tape. Each Fired uses exactly that reached check's decisions.
export
readPacketTape : {0 en : DecEq Nat} -> {0 ek : DecEq Bool} ->
  {0 sn : DecEq Nat} -> {0 sk : DecEq Bool} -> {root : Nat} ->
  {moving : Component Bool (\_ => Unit) Unit String} ->
  {0 a, b, z, late, early : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions b z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 incoming : SlotInput sn (Just OwnerBegin) b} ->
  {0 original : Transition a b} -> {0 observation : OriginalChildObservation original} ->
  {0 spine : SlotScanSpine sn sk moving (Just OwnerBegin) trail incoming} ->
  {0 lateEdge : Transition z late} ->
  RelocatedNativePacket en ek sn sk root moving original observation spine early lateEdge ->
  NativePacketTape (fst (packetEdgeDictionaries lateEdge)) (snd (packetEdgeDictionaries lateEdge))
    root moving (observedChild observation) a late
readPacketTape {root} {moving} {a} (NativePacketRelocated en ek original seen _ early earlyCheck lateEdge lateLabel
    childTarget childCheck _ _ controls lifecycle _ _) =
  case controls of
    NativeControlsReached beginEdge _ _ _ opened begin (NativeFinishReached finishEdge _ _ _ finished finish) =>
      case lifecycle of
        NativeLifecycleTailReached retireEdge _ _ _ retired retire (NativeRemoveReached removeEdge _ _ removed remove) =>
          MkNativePacketTape removed
            (MoreTransitions (Fired {before = a} {afterState = early} en ek (OInsert root Root moving) OInsertTag earlyCheck)
              (MoreTransitions (Fired {before = early} {afterState = childTarget}
                (fst (packetEdgeDictionaries original)) (snd (packetEdgeDictionaries original))
                (OInsert 5 (ChildOf 2) (observedChild seen)) OInsertTag childCheck)
                (MoreTransitions (Fired {before = childTarget} {afterState = opened}
                  (fst (packetEdgeDictionaries beginEdge)) (snd (packetEdgeDictionaries beginEdge))
                  (LBegin 2) LBeginTag (checkedBeginReplay begin))
                  (MoreTransitions (Fired {before = opened} {afterState = finished}
                    (fst (packetEdgeDictionaries finishEdge)) (snd (packetEdgeDictionaries finishEdge))
                    (LAdvance 2) LFinishTag (checkedFinishReplay finish))
                    (MoreTransitions (Fired {before = finished} {afterState = retired}
                      (fst (packetEdgeDictionaries retireEdge)) (snd (packetEdgeDictionaries retireEdge))
                      (ORetire 5) ORetireTag (checkedRetireReplay retire))
                      (MoreTransitions (Fired {before = retired} {afterState = removed}
                        (fst (packetEdgeDictionaries removeEdge)) (snd (packetEdgeDictionaries removeEdge))
                        (ORemove 5) ORemoveTag (checkedRemoveReplay remove)) NoTransitions))))))
            Refl (sym (compareActualLateRoot root moving lateEdge lateLabel removed (removeSuccessorFrame remove)))
            (transferRegistryAcceptance (fst (packetEdgeDictionaries removeEdge)) (fst (packetEdgeDictionaries lateEdge))
              (snd (packetEdgeDictionaries removeEdge)) (snd (packetEdgeDictionaries lateEdge)) removed (removeTargetValid remove))
