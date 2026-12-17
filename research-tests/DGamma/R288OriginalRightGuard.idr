module DGamma.R288OriginalRightGuard

import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R279BodyOrchestrationAt
import DGamma.R281InspectReachedActivation
import DGamma.R285StoredOrdinal
import DGamma.R286OpeningRightGuard
import DGamma.R286PaperRightGuard
import DGamma.R286ReadExactRightCase

%default total
%unbound_implicits off

||| Inspect the exact original right slot. The opening always gives the
||| actual positive right guard; only a strict body slot can give an
||| original orchestration role instead.
public export
0 r288OriginalRightGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request (cursorTrace prior)) ->
  (offset : Nat) -> LT offset (actorBlockTransitionCount block) ->
  transitionCount (traceBeforeBlock block) + offset = r285StoredOrdinal prior hit ->
  Either (LT Z offset,
    R279BodyOrchestrationAt block (locatedTransition
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) hit)),
    Not (PaperActivationStep (locatedTransition hit)))
    (accepted : (PaperActivationStep (locatedTransition hit), transitionActor (locatedTransition hit) = rightOwner) **
      r281InspectReachedActivation nameEq rightOwner (locatedTransition hit) = Right accepted)
r288OriginalRightGuard _ prior block hit Z _ at =
  Right (Builtin.snd (Builtin.snd (r286OpeningRightGuard prior block hit
    (sym (trans (sym (plusZeroRightNeutral (transitionCount (traceBeforeBlock block)))) at)))))
r288OriginalRightGuard {nameEq} {leftOwner} {rightOwner} bundle prior block hit (S k) bound at =
  case r286ReadExactRightCase {leftOwner} bundle prior block hit (S k) bound at of
    Left (role, notPaper) => Left (LTESucc LTEZero, role, notPaper)
    Right (_, paper, owns) => Right (Builtin.snd (r286PaperRightGuard nameEq rightOwner (locatedTransition hit) paper owns))
