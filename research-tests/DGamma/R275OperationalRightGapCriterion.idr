module DGamma.R275OperationalRightGapCriterion

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R275CancelRightLTE
import DGamma.R275OperationalRightGapWidth
import DGamma.R275OperationalTargetOrder

%default total
%unbound_implicits off

||| Rewrite the authoritative target membership demand as an exact source
||| bound with the actual native target gap charged against the slot.
public export
0 r275OperationalRightGapCriterion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (rightIn : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
  (slot : Nat) ->
  ((LT slot (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn)) ->
    LT (slot + transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)))
      (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))),
   (LT (slot + transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)))
      (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
    LT slot (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn))))
r275OperationalRightGapCriterion {swap} {blocks} {safety} step rightIn leftIn slot =
  compare (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn))
    (transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)))
    (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
    (r275OperationalRightGapWidth step rightIn leftIn)
  where
    0 compare : (reachedWidth, gap, sourceWidth : Nat) -> reachedWidth + gap = sourceWidth ->
      ((LT slot reachedWidth -> LT (slot + gap) sourceWidth), (LT (slot + gap) sourceWidth -> LT slot reachedWidth))
    compare reachedWidth gap sourceWidth exact =
      (\inside => replace {p = LTE (S (slot + gap))} exact (plusLteMonotoneRight gap (S slot) reachedWidth inside),
       \charged => r275CancelRightLTE (S slot) reachedWidth gap (replace {p = LTE (S (slot + gap))} (sym exact) charged))
