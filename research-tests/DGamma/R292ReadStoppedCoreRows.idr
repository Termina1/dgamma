module DGamma.R292ReadStoppedCoreRows

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R285StoredOrdinal
import DGamma.R291CoreRowsAtHit
import DGamma.R292NativeSiteRows
import DGamma.R292StoppedCoreSite

%default total
%unbound_implicits off

||| Use C06 at the measured core site itself. This reads the reached
||| checked edge and its original counterpart, not a second replay.
public export
0 r292ReadStoppedCoreRows :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, final : SystemState name key value world error} -> (source : Transitions first final) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request (cursorTrace prior)) ->
  {owner : name} -> (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (rightRole : R279BodyOrchestrationAt block (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit))) ->
  {offset, spent, unused : Nat} -> R292StoppedCoreSite prior hit block rightRole offset spent unused ->
  R292NativeSiteRows prior hit owner
r292ReadStoppedCoreRows nameEq keyEq protocol source bundle unique prior hit block rightRole site =
  case r291CoreRowsAtHit nameEq keyEq protocol source bundle unique prior hit block
      (originalCore rightRole) (originalBundle rightRole) (originalBodyExact rightRole) (originalCoreGrammar rightRole)
      (coreSlot site) (slotInCore site) (slotStoredAt site) (sourceNonlife site) of
    (_, paper, rows) => MkR292NativeSiteRows paper rows
