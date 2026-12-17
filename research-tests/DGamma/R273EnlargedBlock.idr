module DGamma.R273EnlargedBlock

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R273EnlargedChecks
import DGamma.R273EnlargedExact
import DGamma.R273PendingChecks
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Only a checked enlargement can install the first-pending grammar
||| on the literal body. Reuse earlier clearance and final activity on
||| their unchanged tape cuts, never the old body's installedness.
public export
0 r273EnlargedBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, root : name} ->
  {component : Component key value world error} -> {beginAt, pendingAt : Nat} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {pending : R239MeasuredSite (OInsert root Root component) OInsertTag pendingAt tape} ->
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt pendingAt pending) ->
  R273PendingChecks observed -> {word : List (Action name key value world error, RuleTag)} ->
  (read : R268ReadWord (exterior observed) ((OInsert root Root component, OInsertTag) :: word)) ->
  R273EnlargedChecks observed read -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape
r273EnlargedBlock observed bare read enlarged =
  MkLocatedOpenEpisodeBlock (pre observed) (opened observed) (cutState (readSplit read)) (earlier observed) (opening observed)
    (appendTransitions (body observed) (cutFront (readSplit read))) (longerInstalled enlarged)
    (ActorWithForcedRoots (body observed) (ownedBody bare) (cutFront (readSplit read)) (orderedSuffix enlarged))
    (cutBack (readSplit read)) (earlierClear bare) (laterClear enlarged) (activeFinally bare) (r273EnlargedExact observed read)
