module DGamma.L2R61ObservedYieldAgreement

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Core
import DGamma.Unified
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Consume the two actual Maybe outcomes and the extensional inverse
||| evidence. This does not equate undo closures or eliminate any stuck
||| foreign-move case; the two successful observations are explicit.
export
0 observedYieldAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (left, right : Maybe (IteratorStageOutcome name key value world error)) ->
  (leftNext, rightNext : EffectState name key value world) ->
  (leftUndo, rightUndo : PartialEffectMap name key value world) ->
  (leftTail, rightTail : IteratorContinuation key value world error) ->
  (0 readLeft : left = Just (IteratorYielded leftNext leftUndo leftTail)) ->
  (0 readRight : right = Just (IteratorYielded rightNext rightUndo rightTail)) ->
  (0 sameTail : leftTail = rightTail) ->
  (0 inverseRelated : PartialMapsEquivalent (EffectStateEquivalence ke) leftUndo rightUndo) ->
  IteratorOutcomeAgreement name key value world error ke left right
observedYieldAgreement {name} {key} {world} {error} {value} ke left right
  leftNext rightNext leftUndo rightUndo leftTail rightTail readLeft readRight sameTail inverseRelated =
  replace {p = \x => IteratorOutcomeAgreement name key value world error ke x right} (sym readLeft)
    (replace {p = \y => IteratorOutcomeAgreement name key value world error ke
      (Just (IteratorYielded leftNext leftUndo leftTail)) y} (sym readRight)
      (IteratorSuccessfulYieldsAgree sameTail inverseRelated))
