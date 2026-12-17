module DGamma.R258RootStages

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R258FirstRootCursor
import DGamma.R258SecondRootCursor
import DGamma.R258SecondMovedRootSite
import DGamma.R258RootCursorPair
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual first result and its physical sealed suffix head.
||| The Finish result is indexed by that head, rest and first target tape.
public export
0 r258RootStages :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (suffix : Transitions last final) ->
  (d1 : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (n1 : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right suffix d1) ->
  {actor, root : name} -> {component : Component key value world error} ->
  (view : R240SuffixHead (replayedSuffix n1) (LAdvance actor)) ->
  (finish : R240FinishSwap name key world error value protocol nameEq keyEq (swappedTrace n1)
    (appendTransitions front (MoreTransitions (movedRight d1) NoTransitions))
    (movedLeft d1) (suffixHead view) (suffixRest view)) ->
  transitionAction left = OInsert root Root component -> transitionTag left = OInsertTag ->
  transitionAction right = LBegin actor -> transitionTag right = LBeginTag ->
  transitionTag (suffixHead view) = LFinishTag ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  R258RootCursorPair name key world error value protocol nameEq keyEq source (swappedTrace n1) (swappedTrace (finishResult finish))
    root component (transitionCount front)
r258RootStages source front left right suffix d1 n1 view finish rootLabel rootTag beginLabel beginTag finishTag unique =
  case r258FirstRootCursor source front left right suffix d1 n1 rootLabel rootTag (PaperBeginStep beginLabel beginTag) unique of
    (reachedOnce ** firstExact) => case r258SecondRootCursor source front left right suffix d1 n1 (suffixHead view) (suffixRest view)
        (finishDiamond finish) (finishResult finish) rootLabel (PaperBeginStep beginLabel beginTag)
        (PaperFinishStep (suffixAction view) finishTag) unique
        (r258SecondMovedRootSite front d1 n1 (finishDiamond finish) (finishResult finish) rootLabel rootTag) of
      (reachedTwice ** secondExact) => MkR258RootCursorPair reachedOnce reachedTwice firstExact secondExact
