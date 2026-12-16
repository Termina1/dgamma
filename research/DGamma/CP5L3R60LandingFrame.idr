module DGamma.CP5L3R60LandingFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60LandingCapture
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The observed landing image reaches the actual post-Advance cut up to
||| the exact ambient/ordered-table relation. It is not a control-only frame.
public export
0 l3r60LandingFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {before, afterState : SystemState name key value world error} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (native : L3R60LandingCapture nameEq keyEq actor before afterState component parent bit table priorUndo view step rest) ->
  EffectStateRelated keyEq
    (setEffectTable @{nameEq} actor (ownedValues (localTable (stageAfter (landingYield native))))
      (setEffectAmbient (localWorld (stageAfter (landingYield native))) (projectEffectState @{nameEq} before)))
    (projectEffectState @{nameEq} afterState)
l3r60LandingFrame {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {before} {afterState}
    {component} {parent} {bit} {table} {priorUndo} {view} {step} {rest} native =
  case actualTransitionEffectFrame nameEq keyEq (LAdvance actor) LDivertTag before afterState (landingChecked native) of
    MkActualEffectFrame framed => case replace {p = \seen => PartialRelated (EffectState name key value world)
      (EffectStateRelated keyEq) seen (Just (projectEffectState @{nameEq} afterState))} nativeRuns framed of
        PartialDefined exactFrame => exactFrame
  where
    0 resolved : resolveEffectValues {name} {key} {value} {world} @{keyEq}
      (dependencies (componentDependencies component)) view (projectEffectState @{nameEq} before) =
        Just (stageCapability (landingYield native))
    resolved = trans (resolveEffectValuesProjected nameEq keyEq (dependencies (componentDependencies component)) view before)
      (stageCapabilityRead (landingYield native))

    0 tableExact : effectTables (projectEffectState @{nameEq} before) actor = ownedValues table
    tableExact = projectedActorTable nameEq actor before
      (MkFiber component parent bit table (Reloading (step :: rest) priorUndo view)) (landingSource native)

    0 nativeRuns : partialEffectMapFor nameEq keyEq (LAdvance actor) LDivertTag before (projectEffectState @{nameEq} before) =
      Just (setEffectTable @{nameEq} actor (ownedValues (localTable (stageAfter (landingYield native))))
        (setEffectAmbient (localWorld (stageAfter (landingYield native))) (projectEffectState @{nameEq} before)))
    nativeRuns = rewrite landingSource native in rewrite resolved in rewrite tableExact in rewrite stageRan (landingYield native) in Refl
