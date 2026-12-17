module DGamma.R276OperationalCountRetention

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R275BlockImageRetention
import DGamma.R275OperationalLeftSuffixWidth
import DGamma.R275OperationalRightGapWidth
import DGamma.R275OperationalTargetOrder
import DGamma.R275OperationalFullRetention
import DGamma.R276WidthBudgetCancellation

%default total
%unbound_implicits off

||| Consume observed equal widths of the authoritative reached blocks. The
||| result uses their actual gap and actual trailing exterior; no historical
||| constructor or package is identified by an assumed equality.
public export
0 r276OperationalCountRetention : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (rightIn : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
  actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn) = actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) ->
  actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn) = actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) ->
  (transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)) = Z,
   transitionCount (traceAfterBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)) = transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
   R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)) (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn),
   R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)) (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn))
r276OperationalCountRetention {swap} {blocks} {safety} step rightIn leftIn rightWidth leftWidth =
  case r276WidthBudgetCancellation (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn))
    (transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn))) (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn))
    (transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) (transitionCount (traceAfterBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)))
    (r275OperationalRightGapWidth step rightIn leftIn) (r275OperationalLeftSuffixWidth step leftIn)
    rightWidth leftWidth of
      (empty, tails) => case snd (r275OperationalFullRetention step rightIn leftIn)
        (empty, replace {p = LTE (transitionCount (traceAfterBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)))} tails reflexive) of
          (keepRight, keepLeft) => (empty, tails, keepRight, keepLeft)
