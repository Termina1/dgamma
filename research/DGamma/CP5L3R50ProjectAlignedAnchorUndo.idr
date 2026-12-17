module DGamma.CP5L3R50ProjectAlignedAnchorUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R50AnchorOutcomeReadback
import DGamma.CP5L3R50AnchorStepAgreement
import DGamma.CP5L3R50ProjectSharedAnchorUndo
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the exact anchor readbacks and equality of the literal local result
||| to project the two already witnessed outcome agreements. Even on the
||| right, materialization uses that side's actor and surrounding tables.
public export
0 l3r50ProjectAlignedAnchorUndo :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (leftActor, rightActor : name) ->
  (component : Component key value world error) ->
  (leftView, rightView : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (left, right : EffectState name key value world) ->
  {leftAfter, rightAfter : EffectState name key value world} ->
  (leftUndo, rightUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) leftView left =
    resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) rightView right ->
  l3r50AnchorLocalInput keyEq (componentProvisions component) leftActor left =
    l3r50AnchorLocalInput keyEq (componentProvisions component) rightActor right ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcomeComponentData nameEq keyEq leftActor component leftView step rest left)
    (Just (IteratorYielded leftAfter (yieldedInverseEffectMap nameEq keyEq leftActor (componentProvisions component) leftUndo) (MkIteratorContinuation rest))) ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcomeComponentData nameEq keyEq rightActor component rightView step rest right)
    (Just (IteratorYielded rightAfter (yieldedInverseEffectMap nameEq keyEq rightActor (componentProvisions component) rightUndo) (MkIteratorContinuation rest))) ->
  (input : LocalState key value world (componentProvisions component)) ->
  LocalStateRuntimeRelated
    (leftUndo (normalizeLocal @{keyEq} (componentProvisions component) input))
    (rightUndo (normalizeLocal @{keyEq} (componentProvisions component) input))
l3r50ProjectAlignedAnchorUndo {name} {key} {world} {error} {value}
    nameEq keyEq leftActor rightActor component leftView rightView step rest left right
    {leftAfter} {rightAfter} leftUndo rightUndo capabilitySame inputSame leftAgreement rightAgreement =
  l3r50ProjectSharedAnchorUndo nameEq keyEq (componentProvisions component) leftActor rightActor rest left right
    {leftAfter} {rightAfter} leftUndo rightUndo
    (map (\cap => runStepEffect step cap (l3r50AnchorLocalInput keyEq (componentProvisions component) leftActor left))
      (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) leftView left))
    (replace {p = \seen => IteratorOutcomeAgreement name key value world error keyEq seen
        (Just (IteratorYielded leftAfter (yieldedInverseEffectMap nameEq keyEq leftActor (componentProvisions component) leftUndo) (MkIteratorContinuation rest)))}
      (l3r50AnchorOutcomeReadback nameEq keyEq leftActor component leftView step rest left) leftAgreement)
    (replace {p = \seen => IteratorOutcomeAgreement name key value world error keyEq seen
        (Just (IteratorYielded rightAfter (yieldedInverseEffectMap nameEq keyEq rightActor (componentProvisions component) rightUndo) (MkIteratorContinuation rest)))}
      (trans (l3r50AnchorOutcomeReadback nameEq keyEq rightActor component rightView step rest right)
        (cong (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) rightActor rest right)
          (sym (l3r50AnchorStepAgreement keyEq step leftActor rightActor leftView rightView left right capabilitySame inputSame))))
      rightAgreement)
