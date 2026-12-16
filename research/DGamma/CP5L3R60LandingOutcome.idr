module DGamma.CP5L3R60LandingOutcome

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R60LandingStage
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the successful image and the exact fixed inverse of the genuine
||| landing generator at its physical input. The stage continuation is the
||| Definition-60 continuation, not a further physical run after Unloading.
public export
0 l3r60LandingOutcome :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (located : LocatedActionOccurrence (LAdvance actor) whole) ->
  (native : L3R60LandingCapture nameEq keyEq actor (actionBeforeState located) (actionAfterState located) component parent bit table priorUndo view step rest) ->
  (0 edgeExact : locatedTransition located = Fired nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) ->
  iteratorStageOutcome (l3r60LandingStage located native edgeExact) (projectEffectState @{nameEq} (actionBeforeState located)) =
  Just (IteratorYielded
    (setEffectTable @{nameEq} actor (ownedValues (localTable (stageAfter (landingYield native))))
      (setEffectAmbient (localWorld (stageAfter (landingYield native))) (projectEffectState @{nameEq} (actionBeforeState located))))
    (yieldedInverseEffectMap nameEq keyEq actor (componentProvisions component) (stageInverse (landingYield native)))
    (MkIteratorContinuation rest))
l3r60LandingOutcome {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {component} {parent} {bit} {table} {priorUndo} {view} {step} {rest}
    located native edgeExact =
  rewrite capabilityExact in rewrite actorTableExact in rewrite stageRan (landingYield native) in Refl
  where
    0 capabilityExact : resolveEffectValues {name} {key} {value} {world} @{keyEq}
      (dependencies (componentDependencies component)) view (projectEffectState @{nameEq} (actionBeforeState located)) =
        Just (stageCapability (landingYield native))
    capabilityExact = trans (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view
      (actionBeforeState located)) (stageCapabilityRead (landingYield native))

    0 actorTableExact : effectTables (projectEffectState @{nameEq} (actionBeforeState located)) actor = ownedValues table
    actorTableExact = projectedActorTable nameEq actor (actionBeforeState located)
      (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view)) (landingSource native)
