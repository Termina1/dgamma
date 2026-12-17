module DGamma.R285OriginalRoleHit

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R236ReselectionGeometry
import DGamma.R266EmbedOccurrence
import DGamma.R278ExactOccurrenceSplit
import DGamma.R279BodyOrchestrationAt

%default total
%unbound_implicits off

||| Lift the exact occurrence selected by the original role, first into
||| the body and then into the whole original tape. The core/bundle
||| membership is part of the role, not inferred from the action label.
public export
0 r285OriginalRoleHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  LocatedActionOccurrence (transitionAction leftCell) source
r285OriginalRoleHit {name} {key} {world} {error} {value} {source} {leftBlock} {leftCell} role =
  case orchestrationOrigin role of
    Left (member, _) =>
      complete (DPair.fst (r266EmbedOccurrence (blockBody leftBlock) NoTransitions
        (originalCore role) (originalBundle role) (originalBodyExact role) (local (originalCore role) member)))
    Right (member, _) =>
      complete (DPair.fst (r266EmbedOccurrence (blockBody leftBlock) (originalCore role)
        (originalBundle role) NoTransitions
        (trans (cong (appendTransitions (originalCore role)) (appendEmpty (originalBundle role)))
          (originalBodyExact role)) (local (originalBundle role) member)))
  where
    0 appendEmpty : {start, end : SystemState name key value world error} ->
      (tape : Transitions start end) -> appendTransitions tape NoTransitions = tape
    appendEmpty NoTransitions = Refl
    appendEmpty (MoreTransitions edge rest) = cong (MoreTransitions edge) (appendEmpty rest)

    0 local : {start, end : SystemState name key value world error} ->
      (tape : Transitions start end) -> OccursIn leftCell tape ->
      LocatedActionOccurrence (transitionAction leftCell) tape
    local tape member = case r278ExactOccurrenceSplit leftCell tape member of
      (front ** suffix ** exact) => MkLocatedActionOccurrence _ _ front leftCell suffix Refl exact

    0 complete : LocatedActionOccurrence (transitionAction leftCell) (blockBody leftBlock) ->
      LocatedActionOccurrence (transitionAction leftCell) source
    complete hit = DPair.fst (r266EmbedOccurrence source (prefixToBlockOpening leftBlock)
      (blockBody leftBlock) (traceAfterBlock leftBlock) (r236LocatedNativeSplit leftBlock) hit)
