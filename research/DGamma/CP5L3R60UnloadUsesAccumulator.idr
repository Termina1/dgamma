module DGamma.CP5L3R60UnloadUsesAccumulator

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R60UnloadTransformation
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Read the actual stored Unloading accumulator at the fixed physical
||| origin. The application input may be isolated and need not equal it.
public export
0 l3r60UnloadUsesAccumulator :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (closing : L3R60Unload whole) ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} -> {outcome : Maybe error} ->
  (0 found : lookupFiber @{unloadNameEq closing} (unloadActor closing) (registry (actionBeforeState (unloadAt closing))) =
    Just (MkFiber component parent bit table (Unloading undo view outcome))) ->
  (input : EffectState name key value world) ->
  runTraceEffectTransformation (l3r60UnloadTransformation closing) input =
    accumulatorRuntimeEffectMap (unloadNameEq closing) (unloadKeyEq closing) (unloadActor closing) undo input
l3r60UnloadUsesAccumulator closing found input = rewrite found in Refl
