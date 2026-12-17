module DGamma.R280ContactAdjacentTape

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R280LeftNextCell

import DGamma.R280OriginalCellContact

%default total
%unbound_implicits off

||| Expose the actual adjacent pair at measured original contact. Transport
||| only the input endpoint of the already-read right transition; this is
||| the state equality from the exact same-tape suffix proof.
public export
0 r280ContactAdjacentTape :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {leftCell : Transition l0 l1} -> {rightCell : Transition r0 r1} ->
  {leftMember : OccursIn leftCell (blockBody leftBlock)} ->
  {rightMember : OccursIn rightCell (actorBlockTrace rightBlock)} ->
  (route : R280LeftNextCell leftBlock rightBlock leftCell rightCell leftMember rightMember) ->
  R280OriginalCellContact route ->
  (same : l1 = r0 ** appendTransitions (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route)))
    (MoreTransitions leftCell (MoreTransitions (replace {p = \at => Transition at r1} (sym same) rightCell) (appendTransitions (fst (snd (rightNativeCut route))) (traceAfterBlock rightBlock)))) = source)
r280ContactAdjacentTape {name} {key} {world} {error} {value} {leftBlock} {rightBlock} {leftCell} {rightCell} route contact =
  pair (matchingDependentTail contact)
  where
    0 leftRest : Transitions l1 sourceLast
    leftRest = appendTransitions (fst (snd (leftNativeCut route))) (traceAfterBlock leftBlock)
    0 rightRest : Transitions r1 sourceLast
    rightRest = appendTransitions (fst (snd (rightNativeCut route))) (traceAfterBlock rightBlock)

    0 moveRest : {one, other : SystemState name key value world error} ->
      (a : Transitions one sourceLast) -> (b : Transitions other sourceLast) ->
      (exact : the (at : SystemState name key value world error ** Transitions at sourceLast) (one ** a) = (other ** b)) ->
      replace {p = \at => Transitions at sourceLast} (cong fst exact) a = b
    moveRest _ _ Refl = Refl

    0 join : {a, b, c, d : SystemState name key value world error} ->
      (left : Transition a b) -> (right : Transition c d) -> (earlier : Transitions first a) ->
      (tailA : Transitions b sourceLast) -> (tailB : Transitions d sourceLast) -> (same : b = c) ->
      replace {p = \at => Transitions at sourceLast} same tailA = MoreTransitions right tailB ->
      appendTransitions earlier (MoreTransitions left tailA) = source ->
      appendTransitions earlier (MoreTransitions left (MoreTransitions (replace {p = \at => Transition at d} (sym same) right) tailB)) = source
    join left right earlier _ _ Refl tails leftExact = trans
      (cong (\tail => appendTransitions earlier (MoreTransitions left tail)) (sym tails)) leftExact

    0 pair : the (at : SystemState name key value world error ** Transitions at sourceLast) (l1 ** leftRest) =
      (r0 ** MoreTransitions rightCell rightRest) ->
      (same : l1 = r0 ** appendTransitions (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route)))
        (MoreTransitions leftCell (MoreTransitions (replace {p = \at => Transition at r1} (sym same) rightCell) rightRest)) = source)
    pair exact = (cong fst exact ** join leftCell rightCell
      (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route))) leftRest rightRest
      (cong fst exact) (moveRest leftRest (MoreTransitions rightCell rightRest) exact) (fullLeftSplit contact))
