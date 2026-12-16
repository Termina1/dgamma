module DGamma.CP5L3R50AnchorOutcomeReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.CP5L3R50AnchorOutcome
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor the real Definition-60 evaluator into its literal local result
||| and own-frame materialization, on all three observed branches.
public export
0 l3r50AnchorOutcomeReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (component : Component key value world error) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (anchor : EffectState name key value world) ->
  iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest anchor =
  l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest anchor
    (map (\cap => runStepEffect step cap (l3r50AnchorLocalInput keyEq (componentProvisions component) actor anchor))
      (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view anchor))
l3r50AnchorOutcomeReadback {name} {key} {world} {error} {value} nameEq keyEq actor component view step rest anchor =
  observedCapability (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view anchor) Refl
  where
    0 observedStep :
      (cap : DepValues key value (dependencies (componentDependencies component))) ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view anchor = Just cap ->
      (observed : Either error (LocalState key value world (componentProvisions component),
        LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
      runStepEffect step cap (l3r50AnchorLocalInput keyEq (componentProvisions component) actor anchor) = observed ->
      iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest anchor =
      l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest anchor (Just observed)
    observedStep _ resolved (Left _) ran = rewrite resolved in rewrite ran in Refl
    observedStep _ resolved (Right (_, _)) ran = rewrite resolved in rewrite ran in Refl

    0 observedCapability :
      (observed : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view anchor = observed ->
      iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest anchor =
      l3r50AnchorOutcome nameEq keyEq (componentProvisions component) actor rest anchor
        (map (\cap => runStepEffect step cap (l3r50AnchorLocalInput keyEq (componentProvisions component) actor anchor)) observed)
    observedCapability Nothing resolved = rewrite resolved in Refl
    observedCapability (Just cap) resolved = observedStep cap resolved
      (runStepEffect step cap (l3r50AnchorLocalInput keyEq (componentProvisions component) actor anchor)) Refl
