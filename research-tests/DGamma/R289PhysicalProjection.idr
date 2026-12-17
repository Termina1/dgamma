module DGamma.R289PhysicalProjection

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R289CertifiedTryPhysical
import DGamma.R289PhysicalReadback

%default total
%unbound_implicits off

||| Forget the readback without changing the observation it certifies.
public export
0 r289PhysicalProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (pending : R285PendingLeft prior role) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  R285PhysicalAttempt prior (pendingHit pending) rightBlock
r289PhysicalProjection prior role pending rightBlock =
  DPair.fst (r289CertifiedTryPhysical prior role pending rightBlock)
