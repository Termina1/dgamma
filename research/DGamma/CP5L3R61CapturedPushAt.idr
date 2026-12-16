module DGamma.CP5L3R61CapturedPushAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61IsolatedOutcome
import DGamma.Metatheory
import DGamma.Unified

%default total
%unbound_implicits off

||| Apply Eq. 55 to the inverse outputs at the chosen normalized argument.
||| The same physical prior accumulator receives equal normalized values;
||| no equality of forward images is required.
public export
0 l3r61CapturedPushAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) -> TraceIndependent name key world error value (forwardKeyEq label) whole ->
  (isolated : EffectState name key value world) ->
  L3R56ForeignPath (forwardKeyEq label) (forwardActor label) whole isolated
    (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label))) ->
  (cap : DepValues key value (dependencies (componentDependencies (forwardComponent label)))) ->
  (next : LocalState key value world (componentProvisions (forwardComponent label))) ->
  (moved : LocalState key value world (componentProvisions (forwardComponent label)) -> LocalState key value world (componentProvisions (forwardComponent label))) ->
  (0 resolved : resolveEffectValues @{forwardKeyEq label} (dependencies (componentDependencies (forwardComponent label))) (forwardView label) isolated = Just cap) ->
  (0 ran : runStepEffect (forwardStep label) cap (l3r50AnchorLocalInput
    (forwardKeyEq label) (componentProvisions (forwardComponent label)) (forwardActor label) isolated) = Right (next, moved)) ->
  (input : LocalState key value world (componentProvisions (forwardComponent label))) ->
  pushLocalUndo @{forwardKeyEq label} (componentProvisions (forwardComponent label)) (forwardPriorUndo label) moved input =
  pushLocalUndo @{forwardKeyEq label} (componentProvisions (forwardComponent label)) (forwardPriorUndo label) (snd (l3r61Evaluated label)) input
l3r61CapturedPushAt {name} {key} {world} {error} {value} label independent isolated path cap next moved resolved ran input =
  case observed of
    IteratorSuccessfulYieldsAgree _ maps => cong (forwardPriorUndo label)
      (localStateRuntimeNormalizationEqual (forwardKeyEq label) (componentProvisions (forwardComponent label))
        (yieldedMapsGiveLocalUndoRuntimeRelated (forwardNameEq label) (forwardKeyEq label) (forwardActor label)
          (componentProvisions (forwardComponent label)) moved (snd (l3r61Evaluated label)) maps input))
  where
    0 observed : IteratorOutcomeAgreement name key value world error (forwardKeyEq label)
      (l3r50AnchorOutcome (forwardNameEq label) (forwardKeyEq label) (componentProvisions (forwardComponent label))
        (forwardActor label) (forwardRest label) isolated (Just (Right (next, moved))))
      (l3r50AnchorOutcome (forwardNameEq label) (forwardKeyEq label) (componentProvisions (forwardComponent label))
        (forwardActor label) (forwardRest label) (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label)))
        (Just (Right (fst (l3r61Evaluated label), snd (l3r61Evaluated label)))))
    observed = replace {p = \seen => IteratorOutcomeAgreement name key value world error (forwardKeyEq label) seen
      (l3r50AnchorOutcome (forwardNameEq label) (forwardKeyEq label) (componentProvisions (forwardComponent label))
        (forwardActor label) (forwardRest label) (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label)))
        (Just (Right (fst (l3r61Evaluated label), snd (l3r61Evaluated label)))))}
      (rewrite resolved in rewrite ran in Refl) (l3r61IsolatedOutcome label independent isolated path)
