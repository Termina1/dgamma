module DGamma.L2R61ConsumeObservedAgreement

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

||| Consume actual stability evidence at two successful observations.
||| A caller gets the produced continuation comparison and inverse
||| result at a probe, not any equality of the inverse functions.
export
0 consumeObservedAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (left, right : Maybe (IteratorStageOutcome name key value world error)) ->
  (leftNext, rightNext : EffectState name key value world) ->
  (leftUndo, rightUndo : PartialEffectMap name key value world) ->
  (leftTail, rightTail : IteratorContinuation key value world error) ->
  (0 readLeft : left = Just (IteratorYielded leftNext leftUndo leftTail)) ->
  (0 readRight : right = Just (IteratorYielded rightNext rightUndo rightTail)) ->
  (0 stable : IteratorOutcomeAgreement name key value world error ke left right) ->
  (probe : EffectState name key value world) ->
  (leftTail = rightTail,
   PartialRelated (EffectState name key value world) (EffectStateRelated ke) (leftUndo probe) (rightUndo probe))
consumeObservedAgreement {name} {key} {world} {error} {value} ke left right
  leftNext rightNext leftUndo rightUndo leftTail rightTail readLeft readRight stable probe =
  inspect (replace {p = \x => IteratorOutcomeAgreement name key value world error ke x (Just (IteratorYielded rightNext rightUndo rightTail))} readLeft
    (replace {p = \y => IteratorOutcomeAgreement name key value world error ke left y} readRight stable))
  where
    0 inspect : IteratorOutcomeAgreement name key value world error ke
      (Just (IteratorYielded leftNext leftUndo leftTail)) (Just (IteratorYielded rightNext rightUndo rightTail)) ->
      (leftTail = rightTail,
       PartialRelated (EffectState name key value world) (EffectStateRelated ke) (leftUndo probe) (rightUndo probe))
    inspect (IteratorSuccessfulYieldsAgree continuation related) = (continuation, related probe)
