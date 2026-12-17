module DGamma.CP5L3R57LocatedForwardSuccess

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Invert an actual defined isolated application of the literal native
||| descriptor. Return the observed resolver and callback success, with
||| the exact installed image (not just outcome agreement).
public export
0 l3r57LocatedForwardSuccess :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  (input, image : EffectState name key value world) ->
  runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yielded))) input = Just image ->
  (capability : DepValues key value (dependencies (componentDependencies component)) **
   next : LocalState key value world (componentProvisions component) **
   undo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
    (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view input = Just capability,
     runStepEffect step capability (l3r50AnchorLocalInput keyEq (componentProvisions component) actor input) = Right (next, undo),
     setEffectTable @{nameEq} actor (ownedValues (localTable next)) (setEffectAmbient (localWorld next) input) = image))
l3r57LocatedForwardSuccess {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {view} {step}
    yielded input image ran =
  observeResolution (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view input) Refl
  where
    0 undefinedIsImpossible :
      runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yielded))) input = Nothing -> Void
    undefinedIsImpossible refused = case trans (sym refused) ran of Refl impossible

    0 observeCallback : (capability : DepValues key value (dependencies (componentDependencies component))) ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view input = Just capability ->
      (seen : Either error
        (LocalState key value world (componentProvisions component),
         LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
      runStepEffect step capability (l3r50AnchorLocalInput keyEq (componentProvisions component) actor input) = seen ->
      (next : LocalState key value world (componentProvisions component) **
       undo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
        (runStepEffect step capability (l3r50AnchorLocalInput keyEq (componentProvisions component) actor input) = Right (next, undo),
         setEffectTable @{nameEq} actor (ownedValues (localTable next)) (setEffectAmbient (localWorld next) input) = image))
    observeCallback capability resolved (Left _) callbackRead =
      void (undefinedIsImpossible (rewrite resolved in rewrite callbackRead in Refl))
    observeCallback capability resolved (Right (next, undo)) callbackRead =
      (next ** undo ** (callbackRead, justInjective (trans (sym observedInstall) ran)))
      where
        0 observedInstall : runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yielded))) input =
          Just (setEffectTable @{nameEq} actor (ownedValues (localTable next)) (setEffectAmbient (localWorld next) input))
        observedInstall = rewrite resolved in rewrite callbackRead in Refl

    0 observeResolution : (seen : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view input = seen ->
      (capability : DepValues key value (dependencies (componentDependencies component)) **
       next : LocalState key value world (componentProvisions component) **
       undo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
        (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view input = Just capability,
         runStepEffect step capability (l3r50AnchorLocalInput keyEq (componentProvisions component) actor input) = Right (next, undo),
         setEffectTable @{nameEq} actor (ownedValues (localTable next)) (setEffectAmbient (localWorld next) input) = image))
    observeResolution Nothing resolved = void (undefinedIsImpossible (rewrite resolved in Refl))
    observeResolution (Just capability) resolved =
      case observeCallback capability resolved
          (runStepEffect step capability (l3r50AnchorLocalInput keyEq (componentProvisions component) actor input)) Refl of
        (next ** undo ** (callbackRead, installed)) => (capability ** next ** undo ** (resolved, callbackRead, installed))
