module DGamma.R286OriginalOpeningCut

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R264EqualWidthSuffix
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| At original offset zero, the actual right pullback has exactly the
||| selected Begin's dependent suffix on the original tape. The cut is
||| fixed by the same-tape decomposition, never by equal action labels or
||| by mapping a selected candidate forward.
public export
0 r286OriginalOpeningCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (cursorTrace prior)) ->
  r285StoredOrdinal prior hit = transitionCount (traceBeforeBlock block) ->
  the (at : SystemState name key value world error ** Transitions at sourceLast)
    (actionBeforeState (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit) **
     MoreTransitions (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit))
       (afterActionOccurrence (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit))) =
    (blockPreStart block ** MoreTransitions (beginTransition (blockOpening block))
      (appendTransitions (blockBody block) (traceAfterBlock block)))
r286OriginalOpeningCut {name} {key} {world} {error} {value} {sourceLast} {source} prior block {action} hit at =
  read (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit) at
  where
    0 read : (located : LocatedActionOccurrence action source) ->
      locatedActionOrdinal located = transitionCount (traceBeforeBlock block) ->
      the (at : SystemState name key value world error ** Transitions at sourceLast)
        (actionBeforeState located ** MoreTransitions (locatedTransition located) (afterActionOccurrence located)) =
        (blockPreStart block ** MoreTransitions (beginTransition (blockOpening block))
          (appendTransitions (blockBody block) (traceAfterBlock block)))
    read located ordinal = r264EqualWidthSuffix
      (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) (afterActionOccurrence located))
      (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block))
         (appendTransitions (blockBody block) (traceAfterBlock block)))
      (trans (actionOccurrenceDecomposition located) (sym (blockDecomposition block))) ordinal
