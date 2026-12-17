module DGamma.R285SweepAfterHop

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite
import DGamma.R285CheckLeftSource
import DGamma.R285MovePending
import DGamma.R285OriginalRoleHit
import DGamma.R285PendingLeft
import DGamma.R285StoredOrdinal
import DGamma.R285RunSweep
import DGamma.R285Sweep

%default total
%unbound_implicits off

||| Authenticate the original left of a real R284 hop and begin the
||| bounded sweep on its literal successor cursor, using the certified
||| moved-left occurrence as the seed. Fuel excludes the supplied hop.
export
0 r285SweepAfterHop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  (fuel : Nat) -> (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
  {rightAction : Action name key value world error} ->
  {right : LocatedActionOccurrence rightAction (cursorTrace prior)} ->
  (accepted : R284CertifiedOA prior left right rightOwner) ->
  Either (Not (r285StoredOrdinal prior left = locatedActionOrdinal (r285OriginalRoleHit role)))
    (moved : R284MovedLeftSite accepted **
      origin : r285StoredOrdinal (nextCursor (DPair.fst accepted)) (movedLeft moved) =
         locatedActionOrdinal (r285OriginalRoleHit role) **
      R285Sweep role rightBlock fuel (nextCursor (DPair.fst accepted)) (MkR285PendingLeft (movedLeft moved) origin))
r285SweepAfterHop {prior} fuel role rightBlock left {right} accepted =
  case r285CheckLeftSource prior role left of
    No wrong => Left wrong
    Yes same => case r285MovePending (MkR285PendingLeft {prior} {role} left same) {right} accepted of
      (moved ** origin) => Right (moved ** origin ** r285RunSweep fuel role rightBlock
        (nextCursor (DPair.fst accepted)) (MkR285PendingLeft (movedLeft moved) origin))
