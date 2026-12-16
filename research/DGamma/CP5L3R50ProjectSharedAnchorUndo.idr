module DGamma.CP5L3R50ProjectSharedAnchorUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP5L3R50AnchorOutcome
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret the shared local result in two separate frames. The original
||| successes exclude the unavailable and raised cases. Each map comparison
||| is projected in its own actor coordinate, on the same arbitrary local
||| input after normalization; only the local relations are composed.
public export
0 l3r50ProjectSharedAnchorUndo :
  {name, key, world, error : Type} -> {value : key -> Type} -> {deps : List key} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (provision : CoeffectSpec key) ->
  (leftActor, rightActor : name) -> (rest : List (StepEffect key value world error deps provision)) ->
  (leftAnchor, rightAnchor : EffectState name key value world) ->
  {leftAfter, rightAfter : EffectState name key value world} ->
  (leftUndo, rightUndo : LocalState key value world provision -> LocalState key value world provision) ->
  (shared : Maybe (Either error (LocalState key value world provision,
    LocalState key value world provision -> LocalState key value world provision))) ->
  IteratorOutcomeAgreement name key value world error keyEq
    (l3r50AnchorOutcome nameEq keyEq provision leftActor rest leftAnchor shared)
    (Just (IteratorYielded leftAfter (yieldedInverseEffectMap nameEq keyEq leftActor provision leftUndo) (MkIteratorContinuation rest))) ->
  IteratorOutcomeAgreement name key value world error keyEq
    (l3r50AnchorOutcome nameEq keyEq provision rightActor rest rightAnchor shared)
    (Just (IteratorYielded rightAfter (yieldedInverseEffectMap nameEq keyEq rightActor provision rightUndo) (MkIteratorContinuation rest))) ->
  (input : LocalState key value world provision) ->
  LocalStateRuntimeRelated
    (leftUndo (normalizeLocal @{keyEq} provision input))
    (rightUndo (normalizeLocal @{keyEq} provision input))
l3r50ProjectSharedAnchorUndo nameEq keyEq provision leftActor rightActor rest leftAnchor rightAnchor
    leftUndo rightUndo (Just (Right (_, commonUndo)))
    (IteratorSuccessfulYieldsAgree _ leftMaps) (IteratorSuccessfulYieldsAgree _ rightMaps) input =
  localStateRuntimeTransitive
    (localStateRuntimeSymmetric
      (yieldedMapsGiveLocalUndoRuntimeRelated nameEq keyEq leftActor provision commonUndo leftUndo leftMaps input))
    (yieldedMapsGiveLocalUndoRuntimeRelated nameEq keyEq rightActor provision commonUndo rightUndo rightMaps input)
