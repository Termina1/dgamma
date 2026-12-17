module DGamma.R261LocatedPhysicalWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R240ActualOutcome
import DGamma.R259PhysicalWord
import DGamma.R261AdvancePrefix
import DGamma.R261EmbedAdvancePrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the block's genuine Begin and decomposition, followed by precisely
||| the inspected body prefix. The contact equality identifies the first
||| absolute slot; the typed physical word retains every actual rule tag.
public export
0 r261LocatedPhysicalWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (at : Nat) -> transitionCount (traceBeforeBlock block) = at ->
  {word : List (Action name key value world error, RuleTag)} ->
  R261AdvancePrefix owner (blockBody block) word ->
  R259PhysicalWord tape at ((LBegin owner, LBeginTag) :: word)
r261LocatedPhysicalWord block at measured leading = R259PhysicalCons
  (r240MeasureLabelled _ (traceBeforeBlock block) (beginTransition (blockOpening block))
    (appendTransitions (blockBody block) (traceAfterBlock block)) (blockDecomposition block) Refl Refl measured)
  (r261EmbedAdvancePrefix _ (prefixToBlockOpening block) (traceAfterBlock block)
    (trans (appendTransitionsAssociative (traceBeforeBlock block)
      (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
      (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block))
    (S at) (trans (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))) (cong S measured)) leading)
