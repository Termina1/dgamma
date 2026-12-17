module DGamma.L2R100PackExternalPacket

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R72CrossedCoreExternal
import DGamma.L2R75NativeRequests
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape

%default total
%unbound_implicits off

||| Package the edge chain once. The two local occurrence witnesses split
||| this very tape, including the actual five-edge prefix of Remove.
export
packExternalPacket : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 root : Nat} -> {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z, late, early, born, opened, finished, retired : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 oldCore : Transitions a z} -> (0 lateEdge : Transition z late) ->
  (removed : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (earlyEdge : Transition a early) -> (birthEdge : Transition early born) ->
  (beginEdge : Transition born opened) -> (finishEdge : Transition opened finished) ->
  (retireEdge : Transition finished retired) -> (removeEdge : Transition retired removed) ->
  (0 word : nativeRequests (MoreTransitions earlyEdge (MoreTransitions birthEdge (MoreTransitions beginEdge
    (MoreTransitions finishEdge (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions)))))) =
      [(OInsert root Root moving, OInsertTag), (OInsert 5 (ChildOf 2) child, OInsertTag), (LBegin 2, LBeginTag),
       (LAdvance 2, LFinishTag), (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]) ->
  (0 width : transitionCount oldCore = 5) ->
  (0 lateLabel : transitionAction lateEdge = OInsert root Root moving) ->
  (0 earlyLabel : transitionAction earlyEdge = OInsert root Root moving) ->
  (0 removeLabel : transitionAction removeEdge = ORemove 5) ->
  (0 oldInternal : (observe : DecEq Nat) -> NoRootOrchestration observe oldCore) ->
  (0 newInternal : (observe : DecEq Nat) -> NoRootOrchestration observe
    (MoreTransitions birthEdge (MoreTransitions beginEdge (MoreTransitions finishEdge
      (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions)))))) ->
  (0 snapshot : runtimeSnapshot late = runtimeSnapshot removed) ->
  (0 valid : registryWellFormed @{ne} @{ke} removed = True) ->
  ExternalPacketTape ne ke root moving child oldCore lateEdge
packExternalPacket {root} {moving} {a} {early} {retired} {oldCore} lateEdge removed earlyEdge birthEdge beginEdge finishEdge
    retireEdge removeEdge word width lateLabel earlyLabel removeLabel oldInternal newInternal snapshot valid =
  MkExternalPacketTape (MkNativePacketTape removed (MoreTransitions earlyEdge five) word snapshot valid)
    width Refl
    (MkLocatedActionOccurrence a early NoTransitions earlyEdge five earlyLabel Refl)
    (MkLocatedActionOccurrence retired removed beforeRemove removeEdge NoTransitions removeLabel Refl)
    Refl Refl
    (\observe, oldTail, newTail, external => crossedCoreExternal observe (OInsert root Root moving) oldCore five
      (oldInternal observe) (newInternal observe) lateEdge earlyEdge lateLabel earlyLabel
      (RootInsertStep lateLabel) (RootInsertStep earlyLabel) oldTail newTail external)
  where
    five : Transitions early removed
    five = MoreTransitions birthEdge (MoreTransitions beginEdge (MoreTransitions finishEdge
      (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions))))

    0 beforeRemove : Transitions a retired
    beforeRemove = MoreTransitions earlyEdge (MoreTransitions birthEdge (MoreTransitions beginEdge
      (MoreTransitions finishEdge (MoreTransitions retireEdge NoTransitions))))
