module DGamma.R278SourceSplitAtBodyCut

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Lift the exact local split to the original full source. Keep the actual
||| prefix through the opening, the chosen edge and the entire native suffix.
public export
0 r278SourceSplitAtBodyCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, before, afterState, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (edge : Transition before afterState) -> (earlier : Transitions (blockStart block) before) ->
  (later : Transitions afterState (blockEnd block)) ->
  appendTransitions earlier (MoreTransitions edge later) = blockBody block ->
  appendTransitions (appendTransitions (prefixToBlockOpening block) earlier)
    (MoreTransitions edge (appendTransitions later (traceAfterBlock block))) = source
r278SourceSplitAtBodyCut block edge earlier later same =
  trans (appendTransitionsAssociative (prefixToBlockOpening block) earlier
    (MoreTransitions edge (appendTransitions later (traceAfterBlock block))))
    (trans (cong (appendTransitions (prefixToBlockOpening block))
      (sym (appendTransitionsAssociative earlier (MoreTransitions edge later) (traceAfterBlock block))))
      (trans (cong (\body => appendTransitions (prefixToBlockOpening block) (appendTransitions body (traceAfterBlock block))) same)
        (trans (appendTransitionsAssociative (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
          (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block))))
