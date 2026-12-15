module DGamma.R258GlobalBundleSplit

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an owning body split to the global tape using that very block's
||| opening and suffix. No numeric interval is guessed from action labels.
public export
0 r258GlobalBundleSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final, cut : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (core : Transitions (blockStart block) cut) -> (bundle : Transitions cut (blockEnd block)) ->
  appendTransitions core bundle = blockBody block ->
  appendTransitions (appendTransitions (prefixToBlockOpening block) core)
    (appendTransitions bundle (traceAfterBlock block)) = tape
r258GlobalBundleSplit block core bundle split =
  trans (appendTransitionsAssociative (prefixToBlockOpening block) core (appendTransitions bundle (traceAfterBlock block)))
    (trans (cong (appendTransitions (prefixToBlockOpening block))
      (trans (sym (appendTransitionsAssociative core bundle (traceAfterBlock block)))
        (cong (\body => appendTransitions body (traceAfterBlock block)) split)))
      (trans (appendTransitionsAssociative (traceBeforeBlock block)
        (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
        (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block)))
