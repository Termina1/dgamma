module DGamma.R290FirstRightNativeRole

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal
import DGamma.R289FirstOrchestration
import DGamma.R290NativeRoleAt
import DGamma.R290ReadNativeRole

%default total
%unbound_implicits off

||| Refine the original right orchestration on C03's negative arm.
||| The selected right hit, original offset, range check, and refusal
||| are fields of the verbatim physical attempt, not a second replay.
public export
0 r290FirstRightNativeRole :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {leftAction : Action name key value world error} ->
  (left : LocatedActionOccurrence leftAction (cursorTrace prior)) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (spent : Nat) -> (attempt : R285PhysicalAttempt prior left block) ->
  R289FirstOrchestration prior left block spent attempt ->
  (request : Action name key value world error ** right : LocatedActionOccurrence request (cursorTrace prior) **
   near : locatedActionOrdinal right = S (locatedActionOrdinal left) ** offset : Nat **
   bounded : LT offset (actorBlockTransitionCount block) **
   originAt : transitionCount (traceBeforeBlock block) + offset = r285StoredOrdinal prior right **
   outcome : Either (R281ReachedOARefusal nameEq keyEq left right rightOwner) (R284CertifiedOA prior left right rightOwner) **
   (attempt = Right (request ** right ** (near, Right (offset ** (bounded, originAt, outcome)))),
    offset = spent, LT Z offset, Not (PaperActivationStep (locatedTransition right)),
    (role : R279BodyOrchestrationAt block (locatedTransition
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) right)) **
     R290NativeRoleAt (orchestrationOrigin role))))
r290FirstRightNativeRole _ _ _ _ (Left _) no = void no
r290FirstRightNativeRole _ _ _ _ (Right (_ ** _ ** (_, Left _))) no = void no
r290FirstRightNativeRole _ _ _ _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Right _))))) no = void no
r290FirstRightNativeRole _ _ _ _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Left (Left _)))))) no = void no
r290FirstRightNativeRole _ _ _ _
    (Right (request ** right ** (near, Right (offset ** (bounded, originAt, Left (Right reason))))))
    (charged, positive, role, notPaper) =
  (request ** right ** near ** offset ** bounded ** originAt ** Left (Right reason) **
    (Refl, charged, positive, notPaper, (role ** r290ReadNativeRole role)))
