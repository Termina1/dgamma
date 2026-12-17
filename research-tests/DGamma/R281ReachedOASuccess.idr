module DGamma.R281ReachedOASuccess

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence for the one licensed reached O/A branch, not an unrestricted
||| worklist step. The two exact hit indices fix the physical inputs; the
||| next cursor and the nonempty step are tied to the returned node's tape.
public export
record R281ReachedOASuccess
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {first, sourceLast : SystemState name key value world error} {source : Transitions first sourceLast}
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source)
  {leftRequest, rightRequest : Action name key value world error}
  (left : LocatedActionOccurrence leftRequest (cursorTrace prior))
  (right : LocatedActionOccurrence rightRequest (cursorTrace prior))
  (rightOwner : name) where
  constructor MkR281ReachedOASuccess
  0 reachedJoint : actionAfterState left = actionBeforeState right
  0 reachedWidth : S (locatedActionOrdinal left) = locatedActionOrdinal right
  0 reachedFrame : appendTransitions (beforeActionOccurrence left)
    (MoreTransitions (locatedTransition left)
      (MoreTransitions (replace {p = \at => Transition at (actionAfterState right)} (sym reachedJoint) (locatedTransition right))
        (afterActionOccurrence right))) = cursorTrace prior
  reachedControlled : name
  reachedControlAction : Action name key value world error
  reachedControl : O19LocalControl reachedControlled reachedControlAction
  reachedParent : Parent name
  0 reachedRow : R264ControlRow nameEq keyEq reachedParent reachedControlled reachedControl (locatedTransition left)
  0 reachedActivation : PaperActivationStep (locatedTransition right)
  0 reachedActivationOwned : transitionActor (locatedTransition right) = rightOwner
  0 reachedDistinct : Not (reachedControlled = transitionActor (locatedTransition right))
  reachedFiber : Fiber name key value world error
  reachedDiamond : LocalRelationalDiamond name key world error value nameEq keyEq
    (locatedTransition left) (replace {p = \at => Transition at (actionAfterState right)} (sym reachedJoint) (locatedTransition right))
  reachedNode : AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace prior)
    (beforeActionOccurrence left) (locatedTransition left)
    (replace {p = \at => Transition at (actionAfterState right)} (sym reachedJoint) (locatedTransition right))
    (afterActionOccurrence right) reachedDiamond
  0 reachedFound : lookupFiber @{nameEq} reachedControlled (registry (actionBeforeState left)) = Just reachedFiber
  0 reachedMovedFound : lookupFiber @{nameEq} reachedControlled (registry (swappedMiddle reachedDiamond)) = Just reachedFiber
  nextCursor : O19ReachedCursor name key world error value protocol nameEq keyEq source
  0 nextNodeExact : the (finish : SystemState name key value world error ** Transitions first finish)
    (cursorFinal nextCursor ** cursorTrace nextCursor) = (replayedFinal reachedNode ** swappedTrace reachedNode)
  0 nextNodeStep : NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace prior) (cursorTrace nextCursor)
