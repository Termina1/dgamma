module DGamma.R280MeasureOriginalContact

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R280LeftNextCell

import DGamma.R264EqualWidthSuffix
import DGamma.R278SourceSplitAtBodyCut
import DGamma.R280OriginalCellContact

%default total
%unbound_implicits off

||| Lift both literal block cuts to the original full tape and compare the
||| observed widths. At contact, equal-width suffix identification joins
||| the state after the left cell to the actual right cell's input.
public export
0 r280MeasureOriginalContact :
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
  Either (Not (S (transitionCount (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route)))) = transitionCount (appendTransitions (traceBeforeBlock rightBlock) (fst (rightNativeCut route)))))
    (R280OriginalCellContact route)
r280MeasureOriginalContact {name} {key} {world} {error} {value} {leftBlock} {rightBlock} {leftCell} {rightCell} route =
  case decEq (S (transitionCount leftFront)) (transitionCount rightFront) of
    No apart => Left apart
    Yes same => Right (MkR280OriginalCellContact leftExact rightExact same
      (r264EqualWidthSuffix (appendTransitions leftFront (MoreTransitions leftCell NoTransitions)) leftRest
        rightFront (MoreTransitions rightCell rightRest)
        (trans (appendTransitionsAssociative leftFront (MoreTransitions leftCell NoTransitions) leftRest)
          (trans leftExact (sym rightExact)))
        (trans (oneMore leftFront leftCell) same)))
  where
    0 leftFront : Transitions first l0
    leftFront = appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route))
    0 rightFront : Transitions first r0
    rightFront = appendTransitions (traceBeforeBlock rightBlock) (fst (rightNativeCut route))
    0 leftRest : Transitions l1 sourceLast
    leftRest = appendTransitions (fst (snd (leftNativeCut route))) (traceAfterBlock leftBlock)
    0 rightRest : Transitions r1 sourceLast
    rightRest = appendTransitions (fst (snd (rightNativeCut route))) (traceAfterBlock rightBlock)

    0 leftExact : appendTransitions leftFront (MoreTransitions leftCell leftRest) = source
    leftExact = r278SourceSplitAtBodyCut leftBlock leftCell (fst (leftNativeCut route))
      (fst (snd (leftNativeCut route))) (snd (snd (leftNativeCut route)))

    0 rightExact : appendTransitions rightFront (MoreTransitions rightCell rightRest) = source
    rightExact = trans
      (appendTransitionsAssociative (traceBeforeBlock rightBlock) (fst (rightNativeCut route)) (MoreTransitions rightCell rightRest))
      (trans (cong (appendTransitions (traceBeforeBlock rightBlock))
        (trans (sym (appendTransitionsAssociative (fst (rightNativeCut route))
          (MoreTransitions rightCell (fst (snd (rightNativeCut route)))) (traceAfterBlock rightBlock)))
          (cong (\part => appendTransitions part (traceAfterBlock rightBlock)) (snd (snd (rightNativeCut route))))))
        (blockDecomposition rightBlock))

    0 oneMore : {a, b, c : SystemState name key value world error} ->
      (front : Transitions a b) -> (lastStep : Transition b c) ->
      transitionCount (appendTransitions front (MoreTransitions lastStep NoTransitions)) = S (transitionCount front)
    oneMore NoTransitions _ = Refl
    oneMore (MoreTransitions _ tail) lastStep = cong S (oneMore tail lastStep)
