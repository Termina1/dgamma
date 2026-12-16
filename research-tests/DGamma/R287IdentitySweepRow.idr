module DGamma.R287IdentitySweepRow

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R264ControlRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R285PendingLeft
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R286InitialPending
import DGamma.R287RoleControlAt
import DGamma.R287OriginalRowSeed
import DGamma.R287SweepControlLookup

%default total
%unbound_implicits off

||| Derive (rather than assume) the exact terminal lookup on the original
||| identity-seeded run. Its fiber is the original authenticated row and
||| still carries the original prescribed parent, in either role.
public export
0 r287IdentitySweepRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner, controlled : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} -> {fuel : Nat} ->
  (run : R285Sweep role rightBlock fuel
    (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
  {action : Action name key value world error} -> {expected : Parent name} -> (control : O19LocalControl controlled action) ->
  (row : R264ControlRow nameEq keyEq expected controlled control leftCell) ->
  R287RoleControlAt (orchestrationOrigin role) expected control row ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled
     (registry (actionBeforeState (pendingHit (DPair.snd (r285SweepLast run))))) = Just (controlFiber row),
   fiberParent (controlFiber row) = expected)
r287IdentitySweepRow {controlled} _ _ role run control row authentic =
  (r287SweepControlLookup run controlled control (controlRequest row) (controlFiber row) (r287OriginalRowSeed role authentic),
   controlParent row)
