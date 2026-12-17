module DGamma.R291CoreStopAt

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| Additional evidence at the verbatim in-range native veto. The exact
||| physical attempt still owns the reached hit, range and origin. This
||| refinement adds the original right core and corresponding native rows;
||| it gives no evidence for any other attempt constructor.
public export
data R291CoreStopAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {leftAction : Action name key value world error} -> (left : LocatedActionOccurrence leftAction (cursorTrace prior)) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  Nat -> R285PhysicalAttempt prior left block -> Type where
  R291CheckedCoreStop :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
    {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
    {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
    {leftAction, request : Action name key value world error} ->
    {left : LocatedActionOccurrence leftAction (cursorTrace prior)} ->
    {right : LocatedActionOccurrence request (cursorTrace prior)} ->
    {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {offset, spent : Nat} ->
    {near : locatedActionOrdinal right = S (locatedActionOrdinal left)} ->
    {bounded : LT offset (actorBlockTransitionCount block)} ->
    {originAt : transitionCount (traceBeforeBlock block) + offset = r285StoredOrdinal prior right} ->
    {refused : Either (Either (PaperOrchestrationStep (locatedTransition right))
        (Either (r259ReadActivation (transitionAction (locatedTransition right)) (transitionTag (locatedTransition right)) = Nothing)
          (PaperActivationStep (locatedTransition right), Not (transitionActor (locatedTransition right) = rightOwner))))
        (Either (R281ReachedLeftRefusal nameEq keyEq (locatedTransition left))
          (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
            parent : Parent name ** (R264ControlRow nameEq keyEq parent controlled control (locatedTransition left),
              controlled = transitionActor (locatedTransition right))))} ->
    (cut : SystemState name key value world error) ->
    (core : Transitions (blockStart block) cut) -> (attached : Transitions cut (blockEnd block)) ->
    (0 split : appendTransitions core attached = blockBody block) ->
    (0 grammar : ActorLifecycleCore nameEq rightOwner core) ->
    (0 ordered : OrderedForcedRootBundle nameEq rightOwner core [] attached) ->
    (slot : Nat) -> (0 charged : offset = spent) -> (0 strictOffset : offset = S slot) ->
    (0 inCore : LT slot (transitionCount core)) ->
    (0 original : LocatedActionOccurrence request source) ->
    (0 pullback : original = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation prior)) right) ->
    (0 member : OccursIn (locatedTransition original) core) ->
    (0 paper : PaperOrchestrationStep (locatedTransition right)) ->
    (0 sharedRows : Either
      (child : name ** component : Component key value world error **
        (R264RegistrationRow nameEq keyEq child (ChildOf rightOwner) component (locatedTransition original),
         R264RegistrationRow nameEq keyEq child (ChildOf rightOwner) component (locatedTransition right)))
      (child : name ** action : Action name key value world error ** kind : O19LocalControl child action **
        sourceRow : R264ControlRow nameEq keyEq (ChildOf rightOwner) child kind (locatedTransition original) **
        reachedRow : R264ControlRow nameEq keyEq (ChildOf rightOwner) child kind (locatedTransition right) **
        fiberComponent (controlFiber reachedRow) = fiberComponent (controlFiber sourceRow))) ->
    R291CoreStopAt prior left block spent (Right (request ** right ** (near, Right (offset ** (bounded, originAt, Left (Right refused))))))
