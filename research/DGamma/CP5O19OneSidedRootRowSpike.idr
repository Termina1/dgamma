module DGamma.CP5O19OneSidedRootRowSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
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
