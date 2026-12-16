module DGamma.L2R100PacketReadbackCells

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97NativeFinishAt
import DGamma.L2R98NativeRemoveAt
import DGamma.L2R98NativeRetireAt
import DGamma.L2R99OriginalChildObservation

%default total
%unbound_implicits off

||| Flatten the linked R99 observations without computing a tape. Slot
||| evidence and checked readbacks still refer to the same precise cells.
public export
data PacketReadbackCells : (0 root : Nat) -> (0 moving, child : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z, late : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (0 oldCore : Transitions a z) -> (0 oldRoot : Transition z late) -> Type where
  LinkedReadbackCells : (en : DecEq Nat) -> (ek : DecEq Bool) ->
    {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
    {0 a, b, oldOpened, oldFinished, oldRetired, z, late : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 openedOwnerRow : Fiber Nat Bool (\_ => Unit) Unit String} ->
    (original : Transition a b) -> (seen : OriginalChildObservation original) ->
    (beginEdge : Transition b oldOpened) -> (finishEdge : Transition oldOpened oldFinished) ->
    (retireEdge : Transition oldFinished oldRetired) -> (removeEdge : Transition oldRetired z) ->
    (lateEdge : Transition z late) -> (0 lateLabel : transitionAction lateEdge = OInsert root Root moving) ->
    (0 beginSeen : PacketEdge OwnerBegin beginEdge) ->
    (0 finishSeen : PacketEdge OwnerFinish finishEdge) ->
    (0 retireSeen : PacketEdge ChildRetire retireEdge) ->
    (0 removeSeen : PacketEdge ChildRemove removeEdge) ->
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
    PacketReadbackCells root moving (observedChild seen)
      (MoreTransitions original (MoreTransitions beginEdge (MoreTransitions finishEdge
        (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions))))) lateEdge
