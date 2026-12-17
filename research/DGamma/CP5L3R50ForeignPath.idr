module DGamma.CP5L3R50ForeignPath

import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| A finite path for one descriptor actor in one actual tape. Each hop
||| names its own owner and transformation, and the next state must be
||| the defined result of that transformation on the current state.
public export
data L3R50ForeignPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> (actor : name) ->
  EffectState name key value world -> EffectState name key value world -> Type where
  L3R50ForeignRefl :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 first, last : SystemState name key value world error} ->
    {0 trace : Transitions first last} -> {0 actor : name} ->
    {0 at : EffectState name key value world} -> L3R50ForeignPath trace actor at at
  L3R50ForeignHop :
    {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 first, last : SystemState name key value world error} ->
    {0 trace : Transitions first last} -> {0 actor : name} ->
    {0 source, next, target : EffectState name key value world} ->
    (owner : name) -> (0 distinct : Not (actor = owner)) ->
    (move : TraceEffectTransformation name key world error value owner trace) ->
    (0 defined : runTraceEffectTransformation move source = Just next) ->
    L3R50ForeignPath trace actor next target ->
    L3R50ForeignPath trace actor source target
