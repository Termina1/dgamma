module DGamma.R286SweepOriginalRole

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R279BodyOrchestrationAt
import DGamma.R281MeasureReachedContact
import DGamma.R285OriginalRoleHit
import DGamma.R285RunSweep
import DGamma.R285Sweep
import DGamma.R286InitialPending
import DGamma.R286OriginalBegin

%default total
%unbound_implicits off

||| Measure directed contact between the actual two original occurrences.
||| At contact, run the unchanged physical scheduler with the entire
||| selected right width, beginning on the identity cursor. No hop is owed
||| in advance: a guard refusal may already stop its first attempt.
public export
0 r286SweepOriginalRole :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  Either (Not (S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock rightBlock)))
    (S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock rightBlock),
     R285Sweep role rightBlock (actorBlockTransitionCount rightBlock)
       (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role))
r286SweepOriginalRole {protocol} {nameEq} {keyEq} {source} bundle unique role rightBlock =
  case r281MeasureReachedContact (r285OriginalRoleHit role) (r286OriginalBegin rightBlock) of
    Left apart => Left apart
    Right (_ ** (adjacent, _)) => Right (adjacent,
      r285RunSweep (actorBlockTransitionCount rightBlock) role rightBlock
        (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role))
