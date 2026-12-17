module DGamma.R289FirstOrchestration

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R259ReadActivation
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R284CertifiedOA
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| At a local stop, ask for the original strict orchestration role of
||| the actual right hit at the first unspent original offset.
public export
0 R289FirstOrchestration :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {leftAction : Action name key value world error} ->
  (left : LocatedActionOccurrence leftAction (cursorTrace prior)) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  Nat -> R285PhysicalAttempt prior left block -> Type
R289FirstOrchestration prior _ block spent (Right (_ ** right ** (_, Right (offset ** (_, _, Left (Right _)))))) =
  (offset = spent, LT Z offset,
    R279BodyOrchestrationAt block (locatedTransition
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) right)),
    Not (PaperActivationStep (locatedTransition right)))
R289FirstOrchestration _ _ _ _ _ = Void
