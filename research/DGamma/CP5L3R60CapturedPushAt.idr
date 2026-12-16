module DGamma.CP5L3R60CapturedPushAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAdvanceOutcome
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R58IsolatedOutcome
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Eq. 55 identifies the two normalized inverse *outputs*, not the next
||| forward images. The older physical accumulator receives exactly the
||| same normalized argument in each push, hence equal pointwise results.
public export
0 l3r60CapturedPushAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor whole component view step rest) ->
  TraceIndependent name key world error value keyEq whole ->
  (isolated : EffectState name key value world) ->
  L3R56ForeignPath keyEq actor whole isolated (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded))) ->
  (cap : DepValues key value (dependencies (componentDependencies component))) ->
  (next : LocalState key value world (componentProvisions component)) ->
  (moved : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (0 resolved : resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view isolated = Just cap) ->
  (0 ran : runStepEffect step cap (l3r50AnchorLocalInput keyEq (componentProvisions component) actor isolated) = Right (next, moved)) ->
  (input : LocalState key value world (componentProvisions component)) ->
  pushLocalUndo @{keyEq} (componentProvisions component) (atYieldPriorUndo yielded) moved input =
  pushLocalUndo @{keyEq} (componentProvisions component) (atYieldPriorUndo yielded)
    (stageInverse (nativeEvaluation (atYieldNative yielded))) input
l3r60CapturedPushAt {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {view} {step} {rest}
    yielded independent isolated path cap next moved resolved ran input =
  case observed of
    IteratorSuccessfulYieldsAgree _ maps => cong (atYieldPriorUndo yielded)
      (localStateRuntimeNormalizationEqual keyEq (componentProvisions component)
        (yieldedMapsGiveLocalUndoRuntimeRelated nameEq keyEq actor (componentProvisions component)
          moved (stageInverse (nativeEvaluation (atYieldNative yielded))) maps input))
  where
    0 observed : IteratorOutcomeAgreement name key value world error keyEq
      (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest isolated (Just (Right (next, moved))))
      (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest
        (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded)))
        (Just (Right (stageAfter (nativeEvaluation (atYieldNative yielded)), stageInverse (nativeEvaluation (atYieldNative yielded))))))
    observed = replace {p = \seen => IteratorOutcomeAgreement name key value world error keyEq seen
      (l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest
        (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded)))
        (Just (Right (stageAfter (nativeEvaluation (atYieldNative yielded)), stageInverse (nativeEvaluation (atYieldNative yielded))))))}
      (rewrite resolved in rewrite ran in Refl) (l3r58IsolatedOutcome yielded independent isolated path)
