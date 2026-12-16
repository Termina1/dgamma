module DGamma.L2R100PackNativeReadbacks

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R95NativeLookupObservation
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97NativeFinishAt
import DGamma.L2R98CompareActualLateRoot
import DGamma.L2R98NativeRemoveAt
import DGamma.L2R98NativeRetireAt
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100FivePacketInternal
import DGamma.L2R100PackExternalPacket


%default total
%unbound_implicits off

||| Use the checked readback cells at their explicit old and reached
||| boundaries. Only this packaging step constructs the reached tape.
export
packNativeReadbacks : (en : DecEq Nat) -> (ek : DecEq Bool) -> (root : Nat) ->
  (moving : Component Bool (\_ => Unit) Unit String) ->
  {0 a, b, oldOpened, oldFinished, oldRetired, z, late : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 openedOwnerRow : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (original : Transition a b) -> (seen : OriginalChildObservation original) ->
  (beginEdge : Transition b oldOpened) -> (finishEdge : Transition oldOpened oldFinished) ->
  (retireEdge : Transition oldFinished oldRetired) -> (removeEdge : Transition oldRetired z) ->
  (lateEdge : Transition z late) -> (0 lateLabel : transitionAction lateEdge = OInsert root Root moving) ->
  (0 beginLabel : transitionAction beginEdge = LBegin 2) ->
  (0 finishLabel : transitionAction finishEdge = LAdvance 2) ->
  (0 retireLabel : transitionAction retireEdge = ORetire 5) ->
  (0 removeLabel : transitionAction removeEdge = ORemove 5) ->
  (early, childTarget, opened, finished, retired, removed : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 earlyCheck : checkedApplyAction @{en} @{ek} (OInsert root Root moving) a = Just (OInsertTag, early)) ->
  (0 childCheck : checkedApplyAction @{fst (packetEdgeDictionaries original)} @{snd (packetEdgeDictionaries original)}
    (OInsert 5 (ChildOf 2) (observedChild seen)) early = Just (OInsertTag, childTarget)) ->
  (0 begin : NativeBeginAt (fst (packetEdgeDictionaries beginEdge)) (snd (packetEdgeDictionaries beginEdge))
    root moving (observedChild seen) b oldOpened childTarget opened) ->
  (0 finish : NativeFinishAt (fst (packetEdgeDictionaries finishEdge)) (snd (packetEdgeDictionaries finishEdge))
    root moving (observedChild seen) oldOpened oldFinished opened finished openedOwnerRow) ->
  (0 retire : NativeRetireAt (fst (packetEdgeDictionaries retireEdge)) (snd (packetEdgeDictionaries retireEdge))
    root moving (freshFiber (observedChild seen) (ChildOf 2)) oldFinished oldRetired finished retired) ->
  (0 remove : NativeRemoveAt (fst (packetEdgeDictionaries removeEdge)) (snd (packetEdgeDictionaries removeEdge))
    root moving (observedChild seen) oldRetired z retired removed) ->
  ExternalPacketTape (fst (packetEdgeDictionaries lateEdge)) (snd (packetEdgeDictionaries lateEdge)) root moving (observedChild seen)
    (MoreTransitions original (MoreTransitions beginEdge (MoreTransitions finishEdge
      (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions))))) lateEdge
packNativeReadbacks en ek root moving {a} {b} {oldOpened} {oldFinished} {oldRetired} {z} {late} original seen
    beginEdge finishEdge retireEdge removeEdge lateEdge lateLabel beginLabel finishLabel retireLabel removeLabel
    early childTarget opened finished retired removed earlyCheck childCheck begin finish retire remove =
  packExternalPacket {ne = fst (packetEdgeDictionaries lateEdge)} {ke = snd (packetEdgeDictionaries lateEdge)}
    {root} {moving} {child = observedChild seen} {a} {z} {late} {early}
    {born = childTarget} {opened} {finished} {retired}
    {oldCore = MoreTransitions original (MoreTransitions beginEdge (MoreTransitions finishEdge
      (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions))))} lateEdge removed
    (Fired {before = a} {afterState = early} en ek (OInsert root Root moving) OInsertTag earlyCheck)
    (Fired {before = early} {afterState = childTarget}
      (fst (packetEdgeDictionaries original)) (snd (packetEdgeDictionaries original))
      (OInsert 5 (ChildOf 2) (observedChild seen)) OInsertTag childCheck)
    (Fired {before = childTarget} {afterState = opened}
      (fst (packetEdgeDictionaries beginEdge)) (snd (packetEdgeDictionaries beginEdge))
      (LBegin 2) LBeginTag (checkedBeginReplay begin))
    (Fired {before = opened} {afterState = finished}
      (fst (packetEdgeDictionaries finishEdge)) (snd (packetEdgeDictionaries finishEdge))
      (LAdvance 2) LFinishTag (checkedFinishReplay finish))
    (Fired {before = finished} {afterState = retired}
      (fst (packetEdgeDictionaries retireEdge)) (snd (packetEdgeDictionaries retireEdge))
      (ORetire 5) ORetireTag (checkedRetireReplay retire))
    (Fired {before = retired} {afterState = removed}
      (fst (packetEdgeDictionaries removeEdge)) (snd (packetEdgeDictionaries removeEdge))
      (ORemove 5) ORemoveTag (checkedRemoveReplay remove))
    Refl Refl lateLabel Refl Refl
    (\observe => fivePacketInternal observe (observedChild seen)
      {a} {b} {c = oldOpened} {d = oldFinished} {e = oldRetired} {z}
      original beginEdge finishEdge retireEdge removeEdge
      (originalChildAction seen) beginLabel finishLabel
      retireLabel removeLabel
      (trans (nativeLookupObservation observe (fst (packetEdgeDictionaries retireEdge)) 5 oldFinished) (originalRetireRow retire))
      (trans (nativeLookupObservation observe (fst (packetEdgeDictionaries removeEdge)) 5 oldRetired) (originalRemoveRow remove)))
    (\observe => fivePacketInternal observe (observedChild seen)
      {a = early} {b = childTarget} {c = opened} {d = finished} {e = retired} {z = removed}
      (Fired {before = early} {afterState = childTarget}
        (fst (packetEdgeDictionaries original)) (snd (packetEdgeDictionaries original))
        (OInsert 5 (ChildOf 2) (observedChild seen)) OInsertTag childCheck)
      (Fired {before = childTarget} {afterState = opened}
        (fst (packetEdgeDictionaries beginEdge)) (snd (packetEdgeDictionaries beginEdge))
        (LBegin 2) LBeginTag (checkedBeginReplay begin))
      (Fired {before = opened} {afterState = finished}
        (fst (packetEdgeDictionaries finishEdge)) (snd (packetEdgeDictionaries finishEdge))
        (LAdvance 2) LFinishTag (checkedFinishReplay finish))
      (Fired {before = finished} {afterState = retired}
        (fst (packetEdgeDictionaries retireEdge)) (snd (packetEdgeDictionaries retireEdge))
        (ORetire 5) ORetireTag (checkedRetireReplay retire))
      (Fired {before = retired} {afterState = removed}
        (fst (packetEdgeDictionaries removeEdge)) (snd (packetEdgeDictionaries removeEdge))
        (ORemove 5) ORemoveTag (checkedRemoveReplay remove))
      Refl Refl Refl Refl Refl
      (trans (nativeLookupObservation observe (fst (packetEdgeDictionaries retireEdge)) 5 finished) (reachedRetireRow retire))
      (trans (nativeLookupObservation observe (fst (packetEdgeDictionaries removeEdge)) 5 retired) (reachedRemoveRow remove)))
    (sym (compareActualLateRoot root moving lateEdge lateLabel removed (removeSuccessorFrame remove)))
    (transferRegistryAcceptance (fst (packetEdgeDictionaries removeEdge)) (fst (packetEdgeDictionaries lateEdge))
      (snd (packetEdgeDictionaries removeEdge)) (snd (packetEdgeDictionaries lateEdge)) removed (removeTargetValid remove))
