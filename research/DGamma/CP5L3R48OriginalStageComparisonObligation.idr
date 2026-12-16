module DGamma.CP5L3R48OriginalStageComparisonObligation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48PairedOriginalYields
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48StampedYield
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| TYPE ONLY: sufficient stagewise comparison target, not a new input
||| premise or an assumption of equal origins. Both closures come from the
||| exact original offsets, each with its own origin/capability/callback
||| equations. Lift both at the left actor for comparison in one frame;
||| relating the two actual origin evaluations in that frame is open.
public export
0 L3R48OriginalStageComparisonObligation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL -> Type
L3R48OriginalStageComparisonObligation {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} pair =
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (offset : Nat) -> (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
  PartialMapsEquivalent (EffectStateEquivalence {name} {key} {world} {value} keyEq)
    (yieldedInverseEffectMap nameEq keyEq actor (componentProvisions component)
      (stageInverse (nativeEvaluation (atYieldNative (stampedYield (fst (l3r48PairedOriginalYields pair position)))))))
    (yieldedInverseEffectMap nameEq keyEq actor (componentProvisions component)
      (stageInverse (nativeEvaluation (atYieldNative (stampedYield (snd (l3r48PairedOriginalYields pair position)))))))
