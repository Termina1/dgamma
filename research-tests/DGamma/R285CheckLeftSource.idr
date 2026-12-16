module DGamma.R285CheckLeftSource

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R285OriginalRoleHit
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| Check a supplied reached left hit by its stored original coordinate,
||| not by comparing labels. A wrong source site is a typed refusal.
public export
0 r285CheckLeftSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (hit : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
  Dec (r285StoredOrdinal prior hit = locatedActionOrdinal (r285OriginalRoleHit role))
r285CheckLeftSource prior role hit =
  decEq @{the (DecEq Nat) %search} (r285StoredOrdinal prior hit) (locatedActionOrdinal (r285OriginalRoleHit role))
