module DGamma.CP5L3R64ProjectedHeadFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R57LocatedForwardSuccess
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On a defined projected head application, read the installed image and
||| frame the exact ordered bindings of any other actor at this input.
public export
0 l3r64ProjectedHeadFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (yielded : L3R48LocatedYield nameEq keyEq actor tape component view step rest) ->
  (input, image : EffectState name key value world) ->
  (0 ran : runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield yielded))) input = Just image) ->
  (watcher : name) -> (0 foreignName : Not (watcher = actor)) ->
  bindings (effectTables image watcher) = bindings (effectTables input watcher)
l3r64ProjectedHeadFrame {name} {key} {world} {value} {nameEq} {actor} yielded input image ran watcher foreignName =
  case l3r57LocatedForwardSuccess yielded input image ran of
    (_ ** next ** _ ** (_, _, installed)) =>
      trans (cong (\projection => bindings (effectTables projection watcher)) (sym installed))
        (readWrite (localWorld next) (ownedValues (localTable next)) (decEq @{nameEq} watcher actor) Refl)
  where
    0 readWrite : (ambient : world) -> (table : CoeffectContext key value) ->
      (decision : Dec (watcher = actor)) -> (0 readback : decEq @{nameEq} watcher actor = decision) ->
      bindings (effectTables (setEffectTable @{nameEq} actor table (setEffectAmbient ambient input)) watcher) =
        bindings (effectTables input watcher)
    readWrite _ _ (Yes equal) _ = void (foreignName equal)
    readWrite _ _ (No _) readback = rewrite readback in Refl
