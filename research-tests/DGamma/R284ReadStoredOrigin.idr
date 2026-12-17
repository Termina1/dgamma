module DGamma.R284ReadStoredOrigin

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike

import DGamma.R282OARequests

import Data.List
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R284AcceptedSites
import DGamma.R284LastCursor
import DGamma.R284OAExecution

import DGamma.R282PullSiteOrdinals
import DGamma.R282ReadScriptOrigin

import DGamma.R284StoredPrefix

%default total
%unbound_implicits off

||| Evaluate the original occurrence pullback from the actual terminal
||| stored history. No axiom about the older dispatcher is needed.
public export
0 r284ReadStoredOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {requests : R282OARequests leftBlock rightBlock n} -> (run : R284OAExecution prior requests) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (cursorTrace (r284LastCursor run))) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation (r284LastCursor run))) hit) =
    r282PullSiteOrdinals (o19CrossingSites (cursorDerivation prior) ++ r284AcceptedSites run) (locatedActionOrdinal hit)
r284ReadStoredOrigin {prior} run hit =
  case r284StoredPrefix run of
    (tail ** (history, sites, _)) => trans
      (cong (\script => locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence script) hit)) history)
      (trans (r282ReadScriptOrigin (o19AppendFinite (cursorDerivation prior) tail) hit)
        (cong (\word => r282PullSiteOrdinals word (locatedActionOrdinal hit))
          (trans (o19AppendFiniteSites (cursorDerivation prior) tail)
            (cong (o19CrossingSites (cursorDerivation prior) ++) sites))))
