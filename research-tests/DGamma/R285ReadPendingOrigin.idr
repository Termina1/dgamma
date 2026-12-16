module DGamma.R285ReadPendingOrigin

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R282PullSiteOrdinals
import DGamma.R282ReadScriptOrigin
import DGamma.R285OriginalRoleHit
import DGamma.R285PendingLeft
import DGamma.R285StoredOrdinal
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R285SweepSites
import DGamma.R285SweepStoredPrefix

%default total
%unbound_implicits off

||| Read back the terminal pending control by folding the incoming sites
||| followed by precisely the accepted sweep sites. This computes the
||| ordinal of the one original occurrence selected by the fixed role.
public export
0 r285ReadPendingOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {fuel : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {pending : R285PendingLeft prior role} -> (run : R285Sweep role rightBlock fuel prior pending) ->
  r282PullSiteOrdinals (o19CrossingSites (cursorDerivation prior) ++ map Builtin.fst (r285SweepSites run))
    (locatedActionOrdinal (pendingHit (DPair.snd (r285SweepLast run)))) =
    locatedActionOrdinal (r285OriginalRoleHit role)
r285ReadPendingOrigin {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    {first} {source} {leftCell} {prior} run =
  case r285SweepStoredPrefix run of
    (tail ** (history, sites, _)) =>
      trans (sym (trans
          (cong (\script => locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence script) hit)) history)
          (trans (r282ReadScriptOrigin (o19AppendFinite (cursorDerivation prior) tail) hit)
            (cong (\word => r282PullSiteOrdinals word (locatedActionOrdinal hit))
              (trans (o19AppendFiniteSites (cursorDerivation prior) tail)
                (cong (o19CrossingSites (cursorDerivation prior) ++) sites))))))
        (pendingOrigin (DPair.snd (r285SweepLast run)))
  where
    0 hit : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace (DPair.fst (r285SweepLast run)))
    hit = pendingHit (DPair.snd (r285SweepLast run))
