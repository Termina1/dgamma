module DGamma.R273PendingBlockRange

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R273PendingBlock
import DGamma.R273PendingChecks
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| The genuine candidate's half-open range has exactly the measured
||| endpoints. The final state is not used as a coordinate.
public export
0 r273PendingBlockRange : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  (checked : R273PendingChecks observed) ->
  (transitionCount (traceBeforeBlock (r273PendingBlock observed checked)) = beginAt,
   transitionCount (prefixToBlockOpening (r273PendingBlock observed checked)) +
     transitionCount (blockBody (r273PendingBlock observed checked)) = pendingAt)
r273PendingBlockRange observed checked =
  (earlierAt observed,
   trans (cong (+ transitionCount (body observed))
     (trans (transitionPrefixLength (earlier observed) (beginTransition (opening observed))) (cong S (earlierAt observed))))
     (bodyEndAt observed))
