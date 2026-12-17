module DGamma.R261AdvanceHead

import DGamma.Calculus

%default total
%unbound_implicits off

||| Exhaustive view of one exact checked edge. The stopping branch rules
||| out both permissible labels at this edge; it is not a trace filter.
public export
data R261AdvanceHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (owner : name) -> {first, next : SystemState name key value world error} -> Transition first next -> Type where
  R261HeadIter : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {first, next : SystemState name key value world error} -> {edge : Transition first next} ->
    (0 request : transitionAction edge = LAdvance owner) -> (0 rule : transitionTag edge = LIterTag) ->
    R261AdvanceHead owner edge
  R261HeadFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {first, next : SystemState name key value world error} -> {edge : Transition first next} ->
    (0 request : transitionAction edge = LAdvance owner) -> (0 rule : transitionTag edge = LFinishTag) ->
    R261AdvanceHead owner edge
  R261HeadStop : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {first, next : SystemState name key value world error} -> {edge : Transition first next} ->
    (0 refused : (transitionAction edge = LAdvance owner,
      Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)) -> Void) ->
    R261AdvanceHead owner edge
