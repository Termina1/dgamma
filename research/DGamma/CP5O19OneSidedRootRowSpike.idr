module DGamma.CP5O19OneSidedRootRowSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ActivationInsertionRowSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native local crossing, not a phase classifier. In the actual A/O
||| producer a root insertion has no child licensor. Name separation is
||| supplied here only for this local crossing; selection below obtains it
||| from the genuine original birth, not the current action value alone.
export
0 o19ActivationRootInsertReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  (root : name) -> (component : Component key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (later : Transitions last finalState) ->
  (appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  PaperActivationStep left -> transitionAction right = OInsert root Root component ->
  Not (root = transitionActor left) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
   AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond)
o19ActivationRootInsertReplay nameEq keyEq protocol root component source earlier left right later
  exact premises activation inserted foreignRoot =
  o19ActivationInsertReplay nameEq keyEq protocol root Root component source earlier left right later
    exact premises activation inserted foreignRoot (\licensor, parent => case parent of _ impossible)

||| Extend an actual row at the exact current adjacent cut. Both the moved
||| labels and the residual word come from the same sealed step.
export
0 o19RootRowCons :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (root : name) -> (component : Component key value world error) ->
  {initial, sourceFinal, before, middle, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (left : Transition before middle) -> (rest : Transitions middle rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter sourceFinal) ->
  transitionAction right = OInsert root Root component -> PaperActivationStep left -> Not (root = transitionActor left) ->
  (previous : O19ExpandedRow name key world error value protocol nameEq keyEq source
    (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later) ->
  O19ExpandedRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later
o19RootRowCons nameEq keyEq protocol root component source earlier left rest right later inserted activation foreignRoot previous =
  consume (o19ActivationRootInsertReplay nameEq keyEq protocol root component
    (cursorTrace (mixedRowCursor (wordRow (expandedRow previous)))) earlier left
    (mixedRowRight (wordRow (expandedRow previous))) (mixedRowRest (wordRow (expandedRow previous)))
    (trans (sym (appendTransitionsAssociative earlier (MoreTransitions left NoTransitions)
      (MoreTransitions (mixedRowRight (wordRow (expandedRow previous))) (mixedRowRest (wordRow (expandedRow previous))))))
      (mixedRowDecomposition (wordRow (expandedRow previous))))
    (cursorBundle (mixedRowCursor (wordRow (expandedRow previous)))) activation
    (trans (mixedRowAction (wordRow (expandedRow previous))) inserted) foreignRoot)
  where
    0 orientation : AdjacentSwapOrientationEvidence left (mixedRowRight (wordRow (expandedRow previous)))
    orientation = AdjacentActivationOrchestration left (mixedRowRight (wordRow (expandedRow previous))) activation
      (PaperInsertStep (trans (mixedRowAction (wordRow (expandedRow previous))) inserted))
    0 consume : (produced : (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left
      (mixedRowRight (wordRow (expandedRow previous))) **
      AdjacentSwapResult name key world error value protocol nameEq keyEq
        (cursorTrace (mixedRowCursor (wordRow (expandedRow previous)))) earlier left
        (mixedRowRight (wordRow (expandedRow previous))) (mixedRowRest (wordRow (expandedRow previous))) diamond)) ->
      O19ExpandedRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later
    consume produced = MkO19ExpandedRow
      (o19WordRowStepObserved nameEq keyEq protocol source earlier left rest right later (expandedRow previous) orientation produced)
      (trans (o19WordRowStepObservedSites nameEq keyEq protocol source earlier left rest right later (expandedRow previous) orientation produced)
        (cong (++ [transitionCount earlier]) (trans (expandedRowSites previous)
          (cong (\count => o19RowSites count (transitionCount rest)) (transitionPrefixLength earlier left)))))

||| Bubble that checked root across the entire owned activation spine.
||| Every earlier root application is reconstructed by the actual A/O
||| laws; there is no future guard, early output, row or diamond premise.
export
0 o19BubbleRootAcrossOwned :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (owner, root : name) -> (component : Component key value world error) ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (left : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) ->
  (exact : appendTransitions earlier (appendTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  transitionAction right = OInsert root Root component -> O19OwnedPaperActivations owner left -> Not (root = owner) ->
  O19ExpandedRow name key world error value protocol nameEq keyEq source earlier left right later
o19BubbleRootAcrossOwned {sourceFinal} {rightAfter} nameEq keyEq protocol owner root component source earlier
  NoTransitions right later exact premises unique inserted owned foreignRoot =
  MkO19ExpandedRow (MkO19WordRow
    (MkO19MixedRow (MkO19ReachedCursor sourceFinal source premises unique FiniteAdjacentSwapDone)
      rightAfter right later exact Refl Refl Refl (Right (PaperInsertStep inserted)) Refl) Refl) Refl
o19BubbleRootAcrossOwned nameEq keyEq protocol owner root component source earlier
  (MoreTransitions left rest) right later exact premises unique inserted owned foreignRoot =
  case owned left OccursHere of
    (activation, leftOwned) =>
      o19RootRowCons nameEq keyEq protocol root component source earlier left rest right later inserted activation
        (\same => foreignRoot (trans same leftOwned))
        (o19BubbleRootAcrossOwned nameEq keyEq protocol owner root component source
          (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later
          (trans (appendTransitionsAssociative earlier (MoreTransitions left NoTransitions)
            (appendTransitions rest (MoreTransitions right later))) exact) premises unique inserted
          (\step, member => owned step (OccursLater member)) foreignRoot)

||| Positional crossing labels. The original bundle grammar, not this
||| payload type, distinguishes a forced root from a standalone input.
public export
data O19OneSidedRightLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> name -> Action name key value world error -> RuleTag -> Type where
  OneSidedOrdinary : {name, key, world, error : Type} -> {value : key -> Type} ->
    {left, right : name} -> {action : Action name key value world error} -> {tag : RuleTag} ->
    O19ExpandedRightLabel left right action tag -> O19OneSidedRightLabel left right action tag
  OneSidedRootInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
    {left, right : name} -> (root : name) -> (component : Component key value world error) ->
    Not (root = left) -> O19OneSidedRightLabel left right (OInsert root Root component) OInsertTag

export
0 o19DispatchOneSidedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, originalLast, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (original : Transitions first originalLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder original) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap original blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq original) ->
  (earlier : Transitions first before) -> (left : Transitions before rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter (cursorFinal current)) ->
  (exact : appendTransitions earlier (appendTransitions left (MoreTransitions right later)) = cursorTrace current) ->
  (owned : O19OwnedPaperActivations (actorLeft swap) left) ->
  (action : Action name key value world error) -> (tag : RuleTag) -> transitionAction right = action -> transitionTag right = tag ->
  O19OneSidedRightLabel (actorLeft swap) (actorRight swap) action tag ->
  O19ExpandedRow name key world error value protocol nameEq keyEq (cursorTrace current) earlier left right later
o19DispatchOneSidedRow nameEq keyEq protocol swap original blocks bundle safety unique current earlier left right later exact owned action tag labelled tagged
  (OneSidedOrdinary ordinary) =
    o19DispatchExpandedRow nameEq keyEq protocol swap original blocks bundle safety unique current earlier left right later
      exact owned action tag labelled tagged ordinary
o19DispatchOneSidedRow nameEq keyEq protocol swap original blocks bundle safety unique current earlier left right later exact owned _ _ labelled tagged
  (OneSidedRootInsert root component distinct) =
    o19BubbleRootAcrossOwned nameEq keyEq protocol (actorLeft swap) root component (cursorTrace current)
      earlier left right later exact (cursorBundle current) (cursorUnique current) labelled owned distinct
