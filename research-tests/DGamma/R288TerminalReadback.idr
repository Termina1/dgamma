module DGamma.R288TerminalReadback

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
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA

%default total
%unbound_implicits off

||| Inspect a supplied local terminal value in place. At its own hit
||| report original strict orchestration or the actual positive right
||| guard and inner seal. This does not equate that seal with any branch
||| of the outer observation, nor replace its refusal.
public export
0 R288TerminalReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  R285PhysicalAttempt prior left block -> Type
R288TerminalReadback {nameEq} {rightOwner} prior role left block
    (Right (_ ** right ** (_, Right (offset ** (_, _, Left (Right _)))))) =
  Either (LT Z offset,
    R279BodyOrchestrationAt block (locatedTransition
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) right)),
    Not (PaperActivationStep (locatedTransition right)))
    ((accepted : (PaperActivationStep (locatedTransition right), transitionActor (locatedTransition right) = rightOwner) **
      r281InspectReachedActivation nameEq rightOwner (locatedTransition right) = Right accepted),
     (seal : R284CertifiedOA prior left right rightOwner ** r285ReplayPhysicalOA prior role rightOwner left right = Right seal))
R288TerminalReadback _ _ _ _ _ = Void
