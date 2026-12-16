module DGamma.R285TryPhysical

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R273TestBlockRange
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R284PhysicalSuccessor
import DGamma.R285PendingLeft
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| Inspect just the actual suffix head after the authenticated control.
||| Screen its original physical block window before dispatching once.
||| A wrong rule, owner, parent, or alias at that hit is not skipped.
export
0 r285TryPhysical :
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
r285TryPhysical {rightOwner} prior role pending rightBlock =
  case r284PhysicalSuccessor (pendingHit pending) of
    Left tapeEnd => Left tapeEnd
    Right (action ** right ** adjacent) =>
      case r273TestBlockRange rightBlock (r285StoredOrdinal prior right) of
        Left outside => Right (action ** right ** (adjacent, Left outside))
        Right (offset ** (bounded, originalAt)) =>
          Right (action ** right ** (adjacent, Right (offset ** (bounded, originalAt,
            r285ReplayPhysicalOA prior role rightOwner (pendingHit pending) right))))
