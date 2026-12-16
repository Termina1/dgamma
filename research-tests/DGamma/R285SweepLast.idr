module DGamma.R285SweepLast

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite
import DGamma.R285PendingLeft
import DGamma.R285Sweep

%default total
%unbound_implicits off

||| Read the literal terminal cursor and authenticated pending left.
||| A blocked observation or exhausted budget introduces no new cursor.
public export
0 r285SweepLast :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {fuel : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {pending : R285PendingLeft prior role} -> R285Sweep role rightBlock fuel prior pending ->
  (final : O19ReachedCursor name key world error value protocol nameEq keyEq source ** R285PendingLeft final role)
r285SweepLast {prior} {pending} R285FuelEnd = (prior ** pending)
r285SweepLast {prior} {pending} (R285Blocked _ _ _) = (prior ** pending)
r285SweepLast (R285Advanced _ _ _ _ _ _ _ _ _ _ rest) = r285SweepLast rest
