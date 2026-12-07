module DGamma.CP5O19ExpandedControlRowSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Input describes actual occurrences in the left spine, with their exact
||| actor. This restriction does not include insertions, controls or Unload.
public export
0 O19OwnedPaperActivations :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  name -> Transitions before afterState -> Type
O19OwnedPaperActivations owner spine =
  {first, last : SystemState name key value world error} ->
  (step : Transition first last) -> OccursIn step spine ->
  (PaperActivationStep step, transitionActor step = owner)

||| The row carries the original control's exact entire fiber back to its
||| reached pre-cut, and an equation for the very same chain's crossed sites.
public export
record O19ControlWordRow
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error}
  (source : Transitions initial sourceFinal) (earlier : Transitions initial before)
  (spine : Transitions before rightBefore) (right : Transition rightBefore rightAfter)
  (later : Transitions rightAfter sourceFinal)
  (controlled : name) (fiber : Fiber name key value world error) where
  constructor MkO19ControlWordRow
  controlWord : O19WordRow name key world error value protocol nameEq keyEq source earlier spine right later
  0 controlAtCut : lookupFiber @{nameEq} controlled (registry before) = Just fiber
  0 controlRowSites : o19CrossingSites (cursorDerivation (mixedRowCursor (wordRow controlWord))) =
    o19RowSites (transitionCount earlier) (transitionCount spine)

||| Consume the structurally shorter row and build the next native node
||| using the actual moved-right label and source fiber from that row.
export
0 o19ControlRowPrepend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, middle, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (left : Transition before middle) -> (rest : Transitions middle rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter sourceFinal) ->
  {controlled : name} -> {action : Action name key value world error} ->
  (fiber : Fiber name key value world error) -> O19LocalControl controlled action -> transitionAction right = action ->
  PaperActivationStep left -> Not (controlled = transitionActor left) ->
  O19ControlWordRow name key world error value protocol nameEq keyEq source
    (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later controlled fiber ->
  O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later controlled fiber
o19ControlRowPrepend nameEq keyEq protocol source earlier left rest right later fiber control action activation distinct previous =
  case o19ActivationControlReplay nameEq keyEq protocol
    (cursorTrace (mixedRowCursor (wordRow (controlWord previous)))) earlier left
    (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous)))
    (trans (sym (appendTransitionsAssociative earlier (MoreTransitions left NoTransitions)
      (MoreTransitions (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous))))))
      (mixedRowDecomposition (wordRow (controlWord previous))))
    (cursorBundle (mixedRowCursor (wordRow (controlWord previous)))) activation control
    (trans (mixedRowAction (wordRow (controlWord previous))) action) distinct fiber (controlAtCut previous) of
      (diamond ** (result, beforeFound)) =>
        finish (AdjacentActivationOrchestration left (mixedRowRight (wordRow (controlWord previous))) activation
          (o19ControlOrchestration (mixedRowRight (wordRow (controlWord previous))) control
            (trans (mixedRowAction (wordRow (controlWord previous))) action))) (diamond ** result) beforeFound
  where
    0 finish :
      (orientation : AdjacentSwapOrientationEvidence left (mixedRowRight (wordRow (controlWord previous)))) ->
      (produced : (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left (mixedRowRight (wordRow (controlWord previous))) **
        AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace (mixedRowCursor (wordRow (controlWord previous))))
          earlier left (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous))) diamond)) ->
      lookupFiber @{nameEq} controlled (registry before) = Just fiber ->
      O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later controlled fiber
    finish orientation produced beforeFound =
      MkO19ControlWordRow
        (o19WordRowStepObserved nameEq keyEq protocol source earlier left rest right later (controlWord previous) orientation produced)
        beforeFound
        (trans (o19WordRowStepObservedSites nameEq keyEq protocol source earlier left rest right later (controlWord previous) orientation produced)
          (cong (\sites => sites ++ [transitionCount earlier])
            (trans (controlRowSites previous)
              (cong (\start => o19RowSites start (transitionCount rest)) (transitionPrefixLength earlier left)))))
