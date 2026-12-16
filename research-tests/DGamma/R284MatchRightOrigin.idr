module DGamma.R284MatchRightOrigin

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R275FiniteOriginCongruent
import DGamma.R280LeftNextCell
import DGamma.R281ReachedNextCells
import DGamma.R282OARequest
import DGamma.R282ReadRequestPositions

import DGamma.Metatheory
import DGamma.Coeffects
import DGamma.R278ExactOccurrenceSplit

%default total
%unbound_implicits off

||| Match a supplied original right slot to a measured hit on the same
||| reached tape through that cursor's stored history. Equal source
||| ordinals identify physical sites even for different action indices.
public export
0 r284MatchRightOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (request : R282OARequest leftBlock rightBlock) ->
  (images : R281ReachedNextCells prior (originalRoute request)) ->
  {measuredAction : Action name key value world error} ->
  (wanted : LocatedActionOccurrence measuredAction (cursorTrace prior)) ->
  Either
    (Not (transitionCount (traceBeforeBlock rightBlock) + transitionCount (fst (rightNativeCut (originalRoute request))) =
          locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) wanted)),
     Not (locatedActionOrdinal (mappedHit (reachedRight images)) = locatedActionOrdinal wanted))
    (transitionCount (traceBeforeBlock rightBlock) + transitionCount (fst (rightNativeCut (originalRoute request))) =
       locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) wanted),
     locatedActionOrdinal (mappedHit (reachedRight images)) = locatedActionOrdinal wanted)
r284MatchRightOrigin {rightBlock} prior request images wanted =
  observe (decEq @{the (DecEq Nat) %search}
    (transitionCount (traceBeforeBlock rightBlock) + transitionCount (fst (rightNativeCut (originalRoute request))))
    (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) wanted)))
  where
    0 sourceRead : locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior))
        (mappedHit (reachedRight images))) =
      transitionCount (traceBeforeBlock rightBlock) + transitionCount (fst (rightNativeCut (originalRoute request)))
    sourceRead = Builtin.snd (r282ReadRequestPositions prior request images)

    0 observe : Dec (transitionCount (traceBeforeBlock rightBlock) + transitionCount (fst (rightNativeCut (originalRoute request))) =
        locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) wanted)) ->
      Either
        (Not (transitionCount (traceBeforeBlock rightBlock) + transitionCount (fst (rightNativeCut (originalRoute request))) =
              locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) wanted)),
         Not (locatedActionOrdinal (mappedHit (reachedRight images)) = locatedActionOrdinal wanted))
        (transitionCount (traceBeforeBlock rightBlock) + transitionCount (fst (rightNativeCut (originalRoute request))) =
           locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) wanted),
         locatedActionOrdinal (mappedHit (reachedRight images)) = locatedActionOrdinal wanted)
    observe (No outside) = Left (outside, \slot => outside (trans (sym sourceRead)
      (r275FiniteOriginCongruent (cursorDerivation prior) (mappedHit (reachedRight images)) wanted slot)))
    observe (Yes exact) = Right (exact, o19FiniteOrdinalInjective (cursorDerivation prior)
      (mappedHit (reachedRight images)) wanted (trans sourceRead exact))
