module DGamma.CP5L3R57YieldOwnEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56PathOwnEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Once the exchange reaches the physical post-yield cut, compare the
||| isolated own output with the actual callback's ordered entries. No
||| comparison of the two ambient coordinates follows from this path.
public export
0 l3r57YieldOwnEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, before, afterState : SystemState name key value world error} -> {whole : Transitions first last} ->
  {edge : Transition before afterState} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (native : L3R48NativeYield nameEq keyEq actor edge component view step rest accum) ->
  {isolatedAfter : EffectState name key value world} ->
  L3R56ForeignPath keyEq actor whole isolatedAfter (projectEffectState @{nameEq} afterState) ->
  bindings (effectTables isolatedAfter actor) = bindings (ownedValues (localTable (stageAfter (nativeEvaluation native))))
l3r57YieldOwnEntries {nameEq} {keyEq} {actor} {afterState} {component} {view} {rest} {accum} native exchanged =
  trans (l3r56PathOwnEntries exchanged) (cong bindings projected)
  where
    0 projected : effectTables (projectEffectState @{nameEq} afterState) actor =
      ownedValues (localTable (stageAfter (nativeEvaluation native)))
    projected = case nativeDestination native of
      Left (_, _, found) => projectedActorTable nameEq actor afterState
        (MkFiber component (nativeParent native) (nativeBit native) (localTable (stageAfter (nativeEvaluation native)))
          (Active (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse (nativeEvaluation native))) view)) found
      Right (_ ** _ ** (_, _, found)) => projectedActorTable nameEq actor afterState
        (MkFiber component (nativeParent native) (nativeBit native) (localTable (stageAfter (nativeEvaluation native)))
          (Reloading rest (pushLocalUndo @{keyEq} (componentProvisions component) accum (stageInverse (nativeEvaluation native))) view)) found
