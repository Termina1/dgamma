module DGamma.R285SweepSites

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
import DGamma.R285StoredOrdinal
import DGamma.R285Sweep

%default total
%unbound_implicits off

||| Successful trajectory in physical attempt order. Each triple lists
||| the crossed left and right slots on that attempt's tape, then the
||| right hit's original slot pulled through that very cursor history.
public export
0 r285SweepSites :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {fuel : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {pending : R285PendingLeft prior role} -> R285Sweep role rightBlock fuel prior pending -> List (Nat, Nat, Nat)
r285SweepSites R285FuelEnd = []
r285SweepSites (R285Blocked _ _ _) = []
r285SweepSites {prior} {pending} (R285Advanced _ right _ _ _ _ _ _ _ _ rest) =
  (locatedActionOrdinal (pendingHit pending), locatedActionOrdinal right, r285StoredOrdinal prior right) :: r285SweepSites rest
