module DGamma.R286OriginalRightMember

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R275BlockHitAt
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| Assign membership to the *actual* original pullback of a reached
||| right hit, from its exact original coordinate and the block cut.
||| No candidate is mapped forward or compared with the scheduler.
public export
0 r286OriginalRightMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (cursorTrace prior)) ->
  (offset : Nat) -> LT offset (actorBlockTransitionCount rightBlock) ->
  transitionCount (traceBeforeBlock rightBlock) + offset = r285StoredOrdinal prior hit ->
  OccursIn (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit))
    (actorBlockTrace rightBlock)
r286OriginalRightMember prior rightBlock hit offset inside originAt =
  r275BlockHitAt rightBlock (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)
    offset inside originAt
