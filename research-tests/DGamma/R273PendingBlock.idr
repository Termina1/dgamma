module DGamma.R273PendingBlock

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R273PendingChecks
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Genuine located block if all native fields pass. It excludes the
||| pending insertion and retains the entire right exterior by design.
public export
0 r273PendingBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  R273PendingChecks observed -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape
r273PendingBlock observed checked =
  MkLocatedOpenEpisodeBlock (pre observed) (opened observed) (stop observed) (earlier observed) (opening observed)
    (body observed) (installedBody checked) (ActorWithoutForcedRoots (body observed) (ownedBody checked))
    (exterior observed) (earlierClear checked) (exteriorClear checked) (activeFinally checked) (intervalExact observed)
