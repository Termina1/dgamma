module DGamma.R291CoreRowsAtHit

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
import DGamma.R264LocatedBodyAlignment
import DGamma.R264RegistrationRow
import DGamma.R279CoreOrchestrationCell
import DGamma.R279ReadCoreOrchestration
import DGamma.R291OriginalHitInCore
import DGamma.R291ReadReachedBirth
import DGamma.R291ReadReachedControl

%default total
%unbound_implicits off

||| Read native rows at one reached hit and its actual pullback, using a
||| measured strict-core slot of the pullback. This is a cut theorem: no
||| attempt sum, terminal/refusal classification, or sweep is an input.
public export
0 r291CoreRowsAtHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, final : SystemState name key value world error} -> (source : Transitions first final) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request (cursorTrace prior)) ->
  {owner : name} -> (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {cut : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> (attached : Transitions cut (blockEnd block)) ->
  appendTransitions core attached = blockBody block -> ActorLifecycleCore nameEq owner core ->
  (slot : Nat) -> LT slot (transitionCount core) ->
  transitionCount (traceBeforeBlock block) + S slot = locatedActionOrdinal
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit) ->
  isLifecycleAction (transitionAction (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit))) = False ->
  (OccursIn (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)) core,
   PaperOrchestrationStep (locatedTransition hit),
   Either
    (child : name ** component : Component key value world error **
      (R264RegistrationRow nameEq keyEq child (ChildOf owner) component (locatedTransition
        (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)),
       R264RegistrationRow nameEq keyEq child (ChildOf owner) component (locatedTransition hit)))
    (child : name ** action : Action name key value world error ** kind : O19LocalControl child action **
      sourceRow : R264ControlRow nameEq keyEq (ChildOf owner) child kind (locatedTransition
        (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)) **
      reachedRow : R264ControlRow nameEq keyEq (ChildOf owner) child kind (locatedTransition hit) **
      fiberComponent (controlFiber reachedRow) = fiberComponent (controlFiber sourceRow)))
r291CoreRowsAtHit {name} {key} {world} {error} {value}
    nameEq keyEq protocol source bundle unique prior hit {owner} block core attached exact grammar slot inside at nonlife =
  case alignedAppendSplit core attached (replace {p = AlignedTransitions name key world error value nameEq keyEq}
      (sym exact) (r264LocatedBodyAlignment block (replayAligned bundle))) of
    (coreAligned, _) => readRows coreAligned
      (r291OriginalHitInCore block core attached exact original slot inside at)
  where
    0 original : LocatedActionOccurrence request source
    original = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit

    0 controlPaper : {child : name} -> {action : Action name key value world error} ->
      O19LocalControl child action -> transitionAction (locatedTransition hit) = action ->
      PaperOrchestrationStep (locatedTransition hit)
    controlPaper LocalRetire actionExact = PaperRetireStep actionExact
    controlPaper LocalRemove actionExact = PaperRemoveStep actionExact

    0 readRows : AlignedTransitions name key world error value nameEq keyEq core -> OccursIn (locatedTransition original) core ->
      (OccursIn (locatedTransition original) core, PaperOrchestrationStep (locatedTransition hit),
       Either
        (child : name ** component : Component key value world error **
          (R264RegistrationRow nameEq keyEq child (ChildOf owner) component (locatedTransition original),
           R264RegistrationRow nameEq keyEq child (ChildOf owner) component (locatedTransition hit)))
        (child : name ** action : Action name key value world error ** kind : O19LocalControl child action **
          sourceRow : R264ControlRow nameEq keyEq (ChildOf owner) child kind (locatedTransition original) **
          reachedRow : R264ControlRow nameEq keyEq (ChildOf owner) child kind (locatedTransition hit) **
          fiberComponent (controlFiber reachedRow) = fiberComponent (controlFiber sourceRow)))
    readRows aligned member = case r279ReadCoreOrchestration nameEq keyEq owner aligned grammar member nonlife of
      R279CoreChildBirth child component sourceRow =>
        case r291ReadReachedBirth nameEq keyEq prior hit child (ChildOf owner) component sourceRow of
          reachedRow => (member, PaperInsertStep (registrationRequest reachedRow), Left (child ** component ** (sourceRow, reachedRow)))
      R279CoreChildControl child kind sourceRow =>
        case r291ReadReachedControl nameEq keyEq protocol source bundle unique prior hit child (ChildOf owner) kind sourceRow of
          (reachedRow ** sameComponent) => (member, controlPaper kind (controlRequest reachedRow),
            Right (child ** _ ** kind ** sourceRow ** reachedRow ** sameComponent))
