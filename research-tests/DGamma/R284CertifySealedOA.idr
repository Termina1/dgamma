module DGamma.R284CertifySealedOA

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R264ControlRow
import Decidable.Equality

import DGamma.R281CarrySealedCursor
import DGamma.R281ReachedOASuccess
import DGamma.R282CarryHopHistory
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA

%default total
%unbound_implicits off

||| Package the one literal carry at the sealing branch. Both cursor and
||| hop are projections of that carry, not arbitrary success inputs.
public export
0 r284CertifySealedOA :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {leftRequest, rightRequest : Action name key value world error} ->
  (left : LocatedActionOccurrence leftRequest (cursorTrace prior)) ->
  (right : LocatedActionOccurrence rightRequest (cursorTrace prior)) ->
  {rightOwner : name} ->
  (0 same : actionAfterState left = actionBeforeState right) ->
  (0 width : S (locatedActionOrdinal left) = locatedActionOrdinal right) ->
  (0 frame : appendTransitions (beforeActionOccurrence left)
    (MoreTransitions (locatedTransition left)
      (MoreTransitions (replace {p = \at => Transition at (actionAfterState right)} (sym same) (locatedTransition right))
        (afterActionOccurrence right))) = cursorTrace prior) ->
  (controlled : name) ->
  (action : Action name key value world error) ->
  (control : O19LocalControl controlled action) ->
  (parent : Parent name) ->
  (0 row : R264ControlRow nameEq keyEq parent controlled control (locatedTransition left)) ->
  (0 activation : PaperActivationStep (locatedTransition right)) ->
  (0 owns : transitionActor (locatedTransition right) = rightOwner) ->
  (0 apart : Not (controlled = transitionActor (locatedTransition right))) ->
  (rowFiber : Fiber name key value world error) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq
    (locatedTransition left) (replace {p = \at => Transition at (actionAfterState right)} (sym same) (locatedTransition right))) ->
  (node : AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace prior)
    (beforeActionOccurrence left) (locatedTransition left)
    (replace {p = \at => Transition at (actionAfterState right)} (sym same) (locatedTransition right))
    (afterActionOccurrence right) diamond) ->
  (0 found : lookupFiber @{nameEq} controlled (registry (actionBeforeState left)) = Just rowFiber) ->
  (0 movedFound : lookupFiber @{nameEq} controlled (registry (swappedMiddle diamond)) = Just rowFiber) ->
  R284CertifiedOA prior left right rightOwner
r284CertifySealedOA {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {first} {source}
    prior left right same width frame controlled action control parent row activation owns apart rowFiber diamond node found movedFound =
  (MkR281ReachedOASuccess same width frame controlled action control parent row activation owns apart
    rowFiber diamond node found movedFound (DPair.fst carry) (Builtin.fst (DPair.snd carry)) (Builtin.snd (DPair.snd carry)) **
    r282CarryHopHistory prior (beforeActionOccurrence left) (locatedTransition left) alignedRight
      (afterActionOccurrence right) diamond node)
  where
    0 alignedRight : Transition (actionAfterState left) (actionAfterState right)
    alignedRight = replace {p = \at => Transition at (actionAfterState right)} (sym same) (locatedTransition right)

    0 carry : (next : O19ReachedCursor name key world error value protocol nameEq keyEq source **
      (the (finish : SystemState name key value world error ** Transitions first finish)
        (cursorFinal next ** cursorTrace next) = (replayedFinal node ** swappedTrace node),
       NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
         (cursorTrace prior) (cursorTrace next)))
    carry = r281CarrySealedCursor prior (beforeActionOccurrence left) (locatedTransition left) alignedRight
      (afterActionOccurrence right) diamond node
