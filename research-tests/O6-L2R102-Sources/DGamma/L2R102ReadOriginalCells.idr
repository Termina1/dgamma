module DGamma.L2R102ReadOriginalCells

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketSlot
import DGamma.L2R99OriginalChildObservation
import DGamma.L2R100PacketReadbackCells
import DGamma.L2R101CursorControls
import DGamma.L2R101RecognizedRequest
import DGamma.L2R101RequestHead

%default total
%unbound_implicits off

||| Read the exact old word and empty child from the existing flat cells.
||| No traversal of a slot spine and no new check of an original request.
export
0 readOriginalCells : {0 root : Nat} -> {0 moving, child : Component Bool (\_ => Unit) Unit String} ->
  {0 a, z, late : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 core : Transitions a z} -> {0 lateEdge : Transition z late} ->
  PacketReadbackCells root moving child core lateEdge ->
  (nativeRequests core = (OInsert 5 (ChildOf 2) child, OInsertTag) :: cursorControls (Just OwnerBegin),
    EmptyChildPayload child)
readOriginalCells {a} {z} (LinkedReadbackCells _ _ {b} {oldOpened} {oldFinished} {oldRetired}
    original seen beginEdge finishEdge retireEdge removeEdge _ _ beginSeen finishSeen retireSeen removeSeen
    _ _ _ _ _ _ _ _ _ _ _ _) = (fullWord, originalChildPayload seen)
  where
    0 prepend : {0 p, q, r : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (edge : Transition p q) -> (tail : Transitions q r) ->
      {0 req : (Action Nat Bool (\_ => Unit) Unit String, RuleTag)} ->
      {0 rest : List (Action Nat Bool (\_ => Unit) Unit String, RuleTag)} ->
      (0 atHead : (transitionAction edge, transitionTag edge) = req) ->
      (0 atTail : nativeRequests tail = rest) -> nativeRequests (MoreTransitions edge tail) = req :: rest
    prepend edge tail atHead atTail = trans (requestHead edge tail) (cong2 (::) atHead atTail)

    0 removeWord : nativeRequests (MoreTransitions removeEdge NoTransitions) = cursorControls (Just ChildRemove)
    removeWord = prepend {p = oldRetired} {q = z} {r = z} removeEdge NoTransitions
      {req = (ORemove 5, ORemoveTag)} {rest = []} (recognizedRequest {slot = ChildRemove} removeEdge removeSeen) Refl

    0 retireWord : nativeRequests (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions)) = cursorControls (Just ChildRetire)
    retireWord = prepend {p = oldFinished} {q = oldRetired} {r = z} retireEdge (MoreTransitions removeEdge NoTransitions)
      {req = (ORetire 5, ORetireTag)} {rest = cursorControls (Just ChildRemove)}
      (recognizedRequest {slot = ChildRetire} retireEdge retireSeen) removeWord

    0 finishWord : nativeRequests (MoreTransitions finishEdge (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions))) =
      cursorControls (Just OwnerFinish)
    finishWord = prepend {p = oldOpened} {q = oldFinished} {r = z} finishEdge
      (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions))
      {req = (LAdvance 2, LFinishTag)} {rest = cursorControls (Just ChildRetire)}
      (recognizedRequest {slot = OwnerFinish} finishEdge finishSeen) retireWord

    0 beginWord : nativeRequests (MoreTransitions beginEdge (MoreTransitions finishEdge
      (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions)))) = cursorControls (Just OwnerBegin)
    beginWord = prepend {p = b} {q = oldOpened} {r = z} beginEdge
      (MoreTransitions finishEdge (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions)))
      {req = (LBegin 2, LBeginTag)} {rest = cursorControls (Just OwnerFinish)}
      (recognizedRequest {slot = OwnerBegin} beginEdge beginSeen) finishWord

    0 fullWord : nativeRequests (MoreTransitions original (MoreTransitions beginEdge (MoreTransitions finishEdge
      (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions))))) =
      (OInsert 5 (ChildOf 2) (observedChild seen), OInsertTag) :: cursorControls (Just OwnerBegin)
    fullWord = prepend {p = a} {q = b} {r = z} original
      (MoreTransitions beginEdge (MoreTransitions finishEdge (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions))))
      {req = (OInsert 5 (ChildOf 2) (observedChild seen), OInsertTag)} {rest = cursorControls (Just OwnerBegin)}
      (cong2 (,) (originalChildAction seen) (originalChildTag seen)) beginWord
