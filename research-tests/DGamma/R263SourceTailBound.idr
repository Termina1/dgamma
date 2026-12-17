module DGamma.R263SourceTailBound

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R236NativeTape
import DGamma.R239PhysicalTail
import DGamma.R263SourceBodyCut
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A mapped origin at a residue-relative coordinate must have a valid
||| local offset. This uses the origin's own strict tape bound, not a
||| successful search for a matching label or an offset hypothesis.
public export
0 r263SourceTailBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (cut : R263SourceBodyCut (blockBody block) word) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {offset : Nat} ->
  R239MeasuredSite request tag (transitionCount (traceBeforeBlock block) + S (length word + offset)) tape ->
  LT offset (transitionCount (appendTransitions (sourceResidue cut) (traceAfterBlock block)))
r263SourceTailBound {tape} {word} block cut {offset} site =
  dropStart (length word) (dropHead (dropStart (transitionCount (traceBeforeBlock block))
    (replace {p = LT (transitionCount (traceBeforeBlock block) + S (length word + offset))} tapeCount
      (replace {p = \at => LT at (transitionCount tape)} (actualOrdinal site) (o19LocatedOrdinalBound (actualOccurrence site))))))
  where
    0 dropStart : (start : Nat) -> {at, end : Nat} -> LT (start + at) (start + end) -> LT at end
    dropStart Z bound = bound
    dropStart (S k) (LTESucc bound) = dropStart k bound

    0 dropHead : {at, end : Nat} -> LT (S at) (S end) -> LT at end
    dropHead (LTESucc bound) = bound

    0 bodyCount : transitionCount (appendTransitions (blockBody block) (traceAfterBlock block)) =
      length word + transitionCount (appendTransitions (sourceResidue cut) (traceAfterBlock block))
    bodyCount = trans (cong transitionCount
      (cong (\segment => appendTransitions segment (traceAfterBlock block)) (sym (sourceBodyExact cut))))
      (trans (cong transitionCount (appendTransitionsAssociative (sourceConsumed cut) (sourceResidue cut) (traceAfterBlock block)))
        (trans (r236NativeAppendCount (sourceConsumed cut) (appendTransitions (sourceResidue cut) (traceAfterBlock block)))
          (cong (+ transitionCount (appendTransitions (sourceResidue cut) (traceAfterBlock block))) (sourceConsumedCount cut))))

    0 tapeCount : transitionCount tape = transitionCount (traceBeforeBlock block) +
      S (length word + transitionCount (appendTransitions (sourceResidue cut) (traceAfterBlock block)))
    tapeCount = trans (cong transitionCount (sym (blockDecomposition block)))
      (trans (r236NativeAppendCount (traceBeforeBlock block)
        (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))))
        (cong (\count => transitionCount (traceBeforeBlock block) + S count) bodyCount))
