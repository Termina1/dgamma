module DGamma.CP5L3R29SyncTrace

import DGamma.Calculus
import DGamma.CP5L3R29RemoveTail

%default total
%unbound_implicits off

||| Shared native actions/tags, followed only on the new tape by removals.
||| No equality of states, checked equations or tape values is assumed.
public export
data L3R29SyncTrace :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {oldStart, oldEnd, newStart, newEnd : SystemState name key value world error} ->
  Transitions oldStart oldEnd -> Transitions newStart newEnd -> Type where
  L3R29SyncEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {oldEnd, newStart, newEnd : SystemState name key value world error} ->
    {newTail : Transitions newStart newEnd} ->
    L3R29RemoveTail newTail -> L3R29SyncTrace
      (the (Transitions oldEnd oldEnd) NoTransitions) newTail
  L3R29SyncNext :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {oldStart, oldMid, oldEnd, newStart, newMid, newEnd :
      SystemState name key value world error} ->
    (oldEdge : Transition oldStart oldMid) -> (newEdge : Transition newStart newMid) ->
    (oldTail : Transitions oldMid oldEnd) -> (newTail : Transitions newMid newEnd) ->
    (0 sameAction : transitionAction oldEdge = transitionAction newEdge) ->
    (0 sameTag : transitionTag oldEdge = transitionTag newEdge) ->
    L3R29SyncTrace oldTail newTail ->
    L3R29SyncTrace (MoreTransitions oldEdge oldTail) (MoreTransitions newEdge newTail)
