module DGamma.R291ReadReachedControl

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedCoreReachSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R247LocatedCheckedEquation
import DGamma.R247ReadControlPhase
import DGamma.R264ControlRow
import DGamma.R265ControlPresent

%default total
%unbound_implicits off

||| Read the actual checked reached control, not a persistent fiber
||| assumption. Resolve both real pre-control lookups to births via the
||| filled replay-cut metadata lemma; only parent/component are equated.
public export
0 r291ReadReachedControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, final : SystemState name key value world error} -> (source : Transitions first final) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request (cursorTrace prior)) ->
  (controlled : name) -> (expected : Parent name) ->
  {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
  (row : R264ControlRow nameEq keyEq expected controlled control (locatedTransition
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit))) ->
  (reached : R264ControlRow nameEq keyEq expected controlled control (locatedTransition hit) **
    fiberComponent (controlFiber reached) = fiberComponent (controlFiber row))
r291ReadReachedControl {name} {key} {world} {error} {value}
    nameEq keyEq protocol source bundle unique prior hit controlled expected {action} control row =
  certify (r265ControlPresent nameEq keyEq controlled control (actionBeforeState hit) (actionAfterState hit)
    (transitionTag (locatedTransition hit)) checked)
  where
    0 origin : LocatedActionOccurrence request source
    origin = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit

    0 labelledHit : LocatedActionOccurrence action (cursorTrace prior)
    labelledHit = MkLocatedActionOccurrence _ _ (beforeActionOccurrence hit) (locatedTransition hit) (afterActionOccurrence hit)
      (trans (locatedAction hit) (trans (sym (locatedAction origin)) (controlRequest row))) (actionOccurrenceDecomposition hit)

    0 checked : checkedApplyAction @{nameEq} @{keyEq} action (actionBeforeState hit) =
      Just (transitionTag (locatedTransition hit), actionAfterState hit)
    checked = r247LocatedCheckedEquation nameEq keyEq (replayAligned (cursorBundle prior)) labelledHit

    0 metadata : (actual : Fiber name key value world error) ->
      lookupFiber @{nameEq} controlled (registry (actionBeforeState hit)) = Just actual ->
      (fiberParent (controlFiber row), fiberComponent (controlFiber row)) = (fiberParent actual, fiberComponent actual)
    metadata actual found = o19ReplayCutMetadata nameEq keyEq protocol source (cursorTrace prior) (cursorDerivation prior)
      (beforeActionOccurrence origin) (MoreTransitions (locatedTransition origin) (afterActionOccurrence origin))
      (actionOccurrenceDecomposition origin) (beforeActionOccurrence hit)
      (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit)) (actionOccurrenceDecomposition hit)
      bundle (cursorBundle prior) unique controlled (controlFiber row) actual (controlLookup row) found

    0 certify : (actual : Fiber name key value world error **
      lookupFiber @{nameEq} controlled (registry (actionBeforeState hit)) = Just actual) ->
      (reached : R264ControlRow nameEq keyEq expected controlled control (locatedTransition hit) **
        fiberComponent (controlFiber reached) = fiberComponent (controlFiber row))
    certify (actual ** found) =
      (MkR264ControlRow actual found (trans (sym (cong Builtin.fst (metadata actual found))) (controlParent row))
        (locatedAction labelledHit) checked
        (r247ReadControlPhase nameEq keyEq (replayAligned (cursorBundle prior)) controlled control labelledHit actual found) **
        sym (cong Builtin.snd (metadata actual found)))
