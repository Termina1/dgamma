module DGamma.R263ResidueSiteOnSource

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R227EmptyRootSyntax
import DGamma.R239PhysicalTail
import DGamma.R263EmbedMeasured
import DGamma.R263SourceBodyCut
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift one ordinal-local site of the residue-plus-exterior to the
||| original tape. Lift through the consumed body, then the Begin, then
||| the original exterior; no new whole-tape cut is constructed.
public export
0 r263ResidueSiteOnSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (cut : R263SourceBodyCut (blockBody block) word) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {offset : Nat} ->
  R239MeasuredSite request tag offset (appendTransitions (sourceResidue cut) (traceAfterBlock block)) ->
  R239MeasuredSite request tag (transitionCount (traceBeforeBlock block) + S (length word + offset)) tape
r263ResidueSiteOnSource {tape} {word} block cut {request} {tag} {offset} site =
  r263EmbedMeasured tape (traceBeforeBlock block)
    (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block)))
    NoTransitions
    (trans (cong (appendTransitions (traceBeforeBlock block)) (emptyRootRightIdentity _)) (blockDecomposition block))
    (r263EmbedMeasured _ (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
      (appendTransitions (blockBody block) (traceAfterBlock block)) NoTransitions
      (cong (MoreTransitions (beginTransition (blockOpening block))) (emptyRootRightIdentity _)) liftBody)
  where
    0 liftBody : R239MeasuredSite request tag (length word + offset)
      (appendTransitions (blockBody block) (traceAfterBlock block))
    liftBody = replace {p = R239MeasuredSite request tag (length word + offset)}
      (trans (sym (appendTransitionsAssociative (sourceConsumed cut) (sourceResidue cut) (traceAfterBlock block)))
        (cong (\segment => appendTransitions segment (traceAfterBlock block)) (sourceBodyExact cut)))
      (replace {p = \width => R239MeasuredSite request tag (width + offset)
        (appendTransitions (sourceConsumed cut) (appendTransitions (sourceResidue cut) (traceAfterBlock block)))}
        (sourceConsumedCount cut)
        (r263EmbedMeasured _ (sourceConsumed cut) (appendTransitions (sourceResidue cut) (traceAfterBlock block)) NoTransitions
          (cong (appendTransitions (sourceConsumed cut)) (emptyRootRightIdentity _)) site))
