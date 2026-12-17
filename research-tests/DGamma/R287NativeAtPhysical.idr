module DGamma.R287NativeAtPhysical

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA

%default total
%unbound_implicits off

||| On the original observation itself, the in-range result is exactly
||| the native result at its own right hit. Other branches carry no claim.
public export
0 R287NativeAtPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) -> (pending : R285PendingLeft prior role) ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  R285PhysicalAttempt prior (pendingHit pending) rightBlock -> Type
R287NativeAtPhysical {rightOwner} prior role pending (Right (_ ** right ** (_, Right (_ ** (_, _, native))))) =
  r285ReplayPhysicalOA prior role rightOwner (pendingHit pending) right = native
R287NativeAtPhysical _ _ _ _ = Unit
