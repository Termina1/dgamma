module DGamma.R287SweepControlLookup

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite
import DGamma.R285PendingLeft
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R287HopControlLookup

%default total
%unbound_implicits off

||| Preserve the same controlled row at the actual pending cut through
||| every R285 advancement. Stop/fuel cases keep the current cut. The
||| parent may therefore be read from the original row, not a new test.
public export
0 r287SweepControlLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {fuel : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {pending : R285PendingLeft prior role} -> (run : R285Sweep role rightBlock fuel prior pending) ->
  {request : Action name key value world error} -> (controlled : name) -> O19LocalControl controlled request ->
  transitionAction leftCell = request -> (row : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (actionBeforeState (pendingHit pending))) = Just row ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled
    (registry (actionBeforeState (pendingHit (DPair.snd (r285SweepLast run))))) = Just row
r287SweepControlLookup R285FuelEnd _ _ _ _ found = found
r287SweepControlLookup (R285Blocked _ _ _) _ _ _ _ found = found
r287SweepControlLookup (R285Advanced _ _ _ _ _ _ seal _ moved _ rest) controlled control request row found =
  r287SweepControlLookup rest controlled control request row (r287HopControlLookup controlled control request row found seal moved)
