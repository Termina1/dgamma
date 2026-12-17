module DGamma.R285Sweep

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite
import DGamma.R285DidSeal
import DGamma.R285OriginalRoleHit
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal
import DGamma.R285TryPhysical

%default total
%unbound_implicits off

||| A finite physical suffix sweep at one original control role and one
||| original right block. The literal observations stay attached to each
||| node; consuming a seal fixes the next tape and pending left.
public export
data R285Sweep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  Nat -> (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  R285PendingLeft prior role -> Type where
  R285FuelEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast, l0, l1 : SystemState name key value world error} ->
    {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {pending : R285PendingLeft prior role} -> R285Sweep role rightBlock Z prior pending
  R285Blocked :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast, l0, l1 : SystemState name key value world error} ->
    {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {fuel : Nat} -> {pending : R285PendingLeft prior role} ->
    (outcome : R285PhysicalAttempt prior (pendingHit pending) rightBlock) ->
    (0 stopped : r285DidSeal {prior} {left = pendingHit pending} {rightBlock} outcome = False) ->
    (0 observed : r285TryPhysical prior role pending rightBlock = outcome) ->
    R285Sweep role rightBlock (S fuel) prior pending
  R285Advanced :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast, l0, l1 : SystemState name key value world error} ->
    {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {fuel : Nat} -> {pending : R285PendingLeft prior role} ->
    (rightAction : Action name key value world error) ->
    (right : LocatedActionOccurrence rightAction (cursorTrace prior)) ->
    (adjacent : locatedActionOrdinal right = S (locatedActionOrdinal (pendingHit pending))) ->
    (offset : Nat) -> (bounded : LTE (S offset) (actorBlockTransitionCount rightBlock)) ->
    (originalAt : transitionCount (traceBeforeBlock rightBlock) + offset = r285StoredOrdinal prior right) ->
    (seal : R284CertifiedOA prior (pendingHit pending) right rightOwner) ->
    (0 observed : r285TryPhysical prior role pending rightBlock =
      Right (rightAction ** right ** (adjacent, Right (offset ** (bounded, originalAt, Right seal))))) ->
    (moved : R284MovedLeftSite seal) ->
    (0 origin : r285StoredOrdinal (nextCursor (DPair.fst seal)) (movedLeft moved) =
      locatedActionOrdinal (r285OriginalRoleHit role)) ->
    R285Sweep role rightBlock fuel (nextCursor (DPair.fst seal)) (MkR285PendingLeft (movedLeft moved) origin) ->
    R285Sweep role rightBlock (S fuel) prior pending
