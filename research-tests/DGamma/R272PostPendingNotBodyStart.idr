module DGamma.R272PostPendingNotBodyStart

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome
import DGamma.R260SameMeasuredLabels

%default total
%unbound_implicits off

||| A complete owner's body must begin right after its own Begin. The
||| immediate post-pending cut cannot be that boundary: its predecessor
||| is literally Root Insert, regardless of grammar on the suffix.
public export
0 r272PostPendingNotBodyStart : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} -> {component : Component key value world error} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} -> {at : Nat} ->
  R239MeasuredSite (OInsert root Root component) OInsertTag at tape ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  Not (transitionCount (prefixToBlockOpening block) = S at)
r272PostPendingNotBodyStart {tape} {owner} {at} pending block bodyAt =
  reject (r240MeasureLabelled tape (traceBeforeBlock block) (beginTransition (blockOpening block))
    (appendTransitions (blockBody block) (traceAfterBlock block)) (blockDecomposition block) Refl Refl
    (cong pred (trans (sym (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block)))) bodyAt)))
  where
    0 reject : R239MeasuredSite (LBegin owner) LBeginTag at tape -> Void
    reject opened = case fst (r260SameMeasuredLabels tape opened pending) of Refl impossible
