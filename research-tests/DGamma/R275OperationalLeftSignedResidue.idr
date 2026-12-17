module DGamma.R275OperationalLeftSignedResidue

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R273AdditiveGap
import DGamma.R275OperationalLeftSuffixWidth

%default total
%unbound_implicits off

||| Report the exact transfer of width at the other end. A shorter or
||| equal reached suffix leaves a matching extension of the reached left
||| block; a strictly longer suffix takes that much from the block. The
||| residue is a native tape count, not a license to annex its cells.
public export
0 r275OperationalLeftSignedResidue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (leftIn : Elem (actorLeft swap) targetOrder) ->
  Either
    (growth : Nat **
      (transitionCount (traceAfterBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)) + growth =
        transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
       actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) + growth =
        actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)))
    (lossPred : Nat **
      (transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + S lossPred =
        transitionCount (traceAfterBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)),
       actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn) + S lossPred =
        actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
r275OperationalLeftSignedResidue {swap} {blocks} {safety} step leftIn =
  classify (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn))
    (transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
    (transitionCount (traceAfterBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)))
    (r275OperationalLeftSuffixWidth step leftIn)
  where
    0 trade : (small, big, short, long, delta : Nat) -> big + short = small + long -> short + delta = long ->
      small + delta = big
    trade small big short long delta budget difference = plusRightCancel (small + delta) big short
      (trans (sym (plusAssociative small delta short))
        (trans (cong (small +) (plusCommutative delta short)) (trans (cong (small +) difference) (sym budget))))

    0 classify : (sourceWidth, targetWidth, sourceTail, targetTail : Nat) -> targetWidth + targetTail = sourceWidth + sourceTail ->
      Either (growth : Nat ** (targetTail + growth = sourceTail, sourceWidth + growth = targetWidth))
        (lossPred : Nat ** (sourceTail + S lossPred = targetTail, targetWidth + S lossPred = sourceWidth))
    classify sourceWidth targetWidth sourceTail targetTail budget = case isLTE targetTail sourceTail of
      Yes shorter => case r273AdditiveGap targetTail sourceTail shorter of
        (growth ** exact) => Left (growth ** (exact, trade sourceWidth targetWidth targetTail sourceTail growth budget exact))
      No longer => case r273AdditiveGap (S sourceTail) targetTail (notLTEImpliesGT longer) of
        (lossPred ** exact) => Right (lossPred ** (trans (sym (plusSuccRightSucc sourceTail lossPred)) exact,
          trade targetWidth sourceWidth sourceTail targetTail (S lossPred) (sym budget)
            (trans (sym (plusSuccRightSucc sourceTail lossPred)) exact)))
