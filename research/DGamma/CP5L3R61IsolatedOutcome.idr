module DGamma.CP5L3R61IsolatedOutcome

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R51OutcomeSymmetric
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56PathOutcomeAgreement
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Outcome
import DGamma.CP5L3R61OutcomeData
import DGamma.CP5L3R61Stage
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Eq. 55 on the stage's own same-original path compares captured inverse
||| and continuation, not the physical and isolated forward images.
public export
0 l3r61IsolatedOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) ->
  TraceIndependent name key world error value (forwardKeyEq label) whole ->
  (isolated : EffectState name key value world) ->
  L3R56ForeignPath (forwardKeyEq label) (forwardActor label) whole isolated
    (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label))) ->
  IteratorOutcomeAgreement name key value world error (forwardKeyEq label)
    (iteratorStageOutcomeComponentData (forwardNameEq label) (forwardKeyEq label) (forwardActor label)
      (forwardComponent label) (forwardView label) (forwardStep label) (forwardRest label) isolated)
    (l3r50AnchorOutcome (forwardNameEq label) (forwardKeyEq label) (componentProvisions (forwardComponent label))
      (forwardActor label) (forwardRest label)
      (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label)))
      (Just (Right (fst (l3r61Evaluated label), snd (l3r61Evaluated label)))))
l3r61IsolatedOutcome {name} {key} {world} {error} {value} label independent isolated path =
  rewrite sym (l3r61OutcomeData label isolated) in l3r51OutcomeSymmetric
    (replace {p = \seen => IteratorOutcomeAgreement name key value world error (forwardKeyEq label) seen
      (iteratorStageOutcome (l3r61Stage label) isolated)}
      (l3r61Outcome label) (l3r56PathOutcomeAgreement (forwardKeyEq label) (l3r61Stage label) independent path))
