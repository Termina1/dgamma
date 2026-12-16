module DGamma.R285RunSweep

import Data.Nat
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
import DGamma.R285DidSeal
import DGamma.R285MovePending
import DGamma.R285OriginalRoleHit
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal
import DGamma.R285Sweep
import DGamma.R285TryPhysical

%default total
%unbound_implicits off

||| Repeat the single physical observation only after a seal, on its
||| exact next cursor with the same original role. Fuel bounds attempts;
||| a non-seal observation is the sole terminal refusal, not skipped.
export
0 r285RunSweep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (fuel : Nat) -> (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (pending : R285PendingLeft prior role) -> R285Sweep role rightBlock fuel prior pending
r285RunSweep Z _ _ _ _ = R285FuelEnd
r285RunSweep {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {source}
    (S leftFuel) role rightBlock prior pending =
  consume (r285RunSweep leftFuel role rightBlock) (r285TryPhysical prior role pending rightBlock) Refl
  where
    0 consume :
      (continue : (at : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
        (control : R285PendingLeft at role) -> R285Sweep role rightBlock leftFuel at control) ->
      (actual : R285PhysicalAttempt prior (pendingHit pending) rightBlock) ->
      (0 observed : r285TryPhysical prior role pending rightBlock = actual) ->
      R285Sweep role rightBlock (S leftFuel) prior pending
    consume _ (Left width) observed = R285Blocked (Left width) Refl observed
    consume _ (Right (action ** right ** (adjacent, Left outside))) observed =
      R285Blocked (Right (action ** right ** (adjacent, Left outside))) Refl observed
    consume _ (Right (action ** right ** (adjacent, Right (offset ** (bounded, originalAt, Left refused))))) observed =
      R285Blocked (Right (action ** right ** (adjacent, Right (offset ** (bounded, originalAt, Left refused))))) Refl observed
    consume continue (Right (action ** right ** (adjacent, Right (offset ** (bounded, originalAt, Right seal))))) observed =
      case r285MovePending pending {right} seal of
        (moved ** origin) => R285Advanced action right adjacent offset bounded originalAt seal observed moved origin
          (continue (nextCursor (DPair.fst seal)) (MkR285PendingLeft (movedLeft moved) origin))
