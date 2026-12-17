module DGamma.R288IdentityPaperRoster

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R279BodyOrchestrationAt
import DGamma.R285OriginalRoleHit
import DGamma.R285PendingLeft
import DGamma.R285Sweep
import DGamma.R285SweepSites
import DGamma.R286InitialPending
import DGamma.R286SerialSweepPrefix
import DGamma.R288OriginalPaperAt
import DGamma.R288SweepPaperRoster

%default total
%unbound_implicits off

||| The actually sealed prefix has owned paper activations at every
||| ordinal of its consecutive original interval, starting at the selected
||| opening. This describes the spent prefix, never the unspent suffix.
public export
0 r288IdentityPaperRoster :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock block) ->
  (run : R285Sweep role block (actorBlockTransitionCount block)
    (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
  All (R288OriginalPaperAt block)
    (iterateN (length (r285SweepSites run)) S (transitionCount (traceBeforeBlock block)))
r288IdentityPaperRoster bundle unique role block contact run =
  case r286SerialSweepPrefix run [] of
    (serial, _) => replace {p = All (R288OriginalPaperAt block)}
      (trans serial (cong (iterateN (length (r285SweepSites run)) S) contact))
      (r288SweepPaperRoster bundle run)
