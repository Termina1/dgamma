module DGamma.CP5L3R57StageDataForwardRelated

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R57LocalInputRelated
import DGamma.CP5L3R57SetRuntimeRelated
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect resolution and the literal normalized callback. On success
||| the returned local output is common, but its two ambient table frames
||| may be proof-distinct. Eq. 55 inverse stability is not used.
public export
0 l3r57StageDataForwardRelated :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (stageKeyEq, relationKeyEq : DecEq key) -> (actor : name) ->
  (fiber : Fiber name key value world error) ->
  (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber))) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber)))) ->
  EffectPartialMapRespects relationKeyEq
    (traceGeneratorRuntimeMap (IteratorForwardRuntime nameEq stageKeyEq actor fiber view step rest))
l3r57StageDataForwardRelated {name} {key} {world} {error} {value}
    nameEq stageKeyEq relationKeyEq actor fiber view step rest left right related =
  observeResolution (resolveEffectValues @{stageKeyEq} (dependencies (componentDependencies (fiberComponent fiber))) view left) Refl
  where
    0 resolutionSame :
      resolveEffectValues @{stageKeyEq} (dependencies (componentDependencies (fiberComponent fiber))) view left =
      resolveEffectValues @{stageKeyEq} (dependencies (componentDependencies (fiberComponent fiber))) view right
    resolutionSame = resolveEffectValuesRelated stageKeyEq (dependencies (componentDependencies (fiberComponent fiber))) view
      (MkEffectStateRelated (ambientExact related) (tablesExact related))

    0 sameInput :
      l3r50AnchorLocalInput stageKeyEq (componentProvisions (fiberComponent fiber)) actor left =
      l3r50AnchorLocalInput stageKeyEq (componentProvisions (fiberComponent fiber)) actor right
    sameInput = l3r57LocalInputRelated stageKeyEq (componentProvisions (fiberComponent fiber)) actor left right
      (MkEffectStateRelated (ambientExact related) (tablesExact related))

    0 observeCallback :
      (capability : DepValues key value (dependencies (componentDependencies (fiberComponent fiber)))) ->
      resolveEffectValues @{stageKeyEq} (dependencies (componentDependencies (fiberComponent fiber))) view left = Just capability ->
      (result : Either error
        (LocalState key value world (componentProvisions (fiberComponent fiber)),
         LocalState key value world (componentProvisions (fiberComponent fiber)) -> LocalState key value world (componentProvisions (fiberComponent fiber)))) ->
      runStepEffect step capability (l3r50AnchorLocalInput stageKeyEq (componentProvisions (fiberComponent fiber)) actor left) = result ->
      PartialRelated (EffectState name key value world) (EffectStateRelated relationKeyEq)
        (traceGeneratorRuntimeMap (IteratorForwardRuntime nameEq stageKeyEq actor fiber view step rest) left)
        (traceGeneratorRuntimeMap (IteratorForwardRuntime nameEq stageKeyEq actor fiber view step rest) right)
    observeCallback capability resolved (Left _) ran =
      rewrite resolved in rewrite trans (sym resolutionSame) resolved in
      rewrite ran in rewrite trans (sym (cong (runStepEffect step capability) sameInput)) ran in PartialUndefined
    observeCallback capability resolved (Right (next, _)) ran =
      rewrite resolved in rewrite trans (sym resolutionSame) resolved in
      rewrite ran in rewrite trans (sym (cong (runStepEffect step capability) sameInput)) ran in
      PartialDefined (l3r57SetRuntimeRelated nameEq relationKeyEq actor
        (localWorld next) (ownedValues (localTable next)) left right related)

    0 observeResolution :
      (seen : Maybe (DepValues key value (dependencies (componentDependencies (fiberComponent fiber))))) ->
      resolveEffectValues @{stageKeyEq} (dependencies (componentDependencies (fiberComponent fiber))) view left = seen ->
      PartialRelated (EffectState name key value world) (EffectStateRelated relationKeyEq)
        (traceGeneratorRuntimeMap (IteratorForwardRuntime nameEq stageKeyEq actor fiber view step rest) left)
        (traceGeneratorRuntimeMap (IteratorForwardRuntime nameEq stageKeyEq actor fiber view step rest) right)
    observeResolution Nothing read = rewrite read in rewrite trans (sym resolutionSame) read in PartialUndefined
    observeResolution (Just capability) read = observeCallback capability read
      (runStepEffect step capability (l3r50AnchorLocalInput stageKeyEq (componentProvisions (fiberComponent fiber)) actor left)) Refl
