module DGamma.L2R60ObservedIteratorMaps

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Read both production generator maps from a successful observation of
||| an actual iterator stage. The inverse already captures this origin;
||| its application point is allowed to be any other effect state.
export
0 observedIteratorMaps : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} -> {actor : name} ->
  (stage : IteratorStage name key world error value actor trace) ->
  (origin, next : EffectState name key value world) -> (undo : PartialEffectMap name key value world) ->
  (continuation : IteratorContinuation key value world error) ->
  (0 yielded : iteratorStageOutcome stage origin = Just (IteratorYielded next undo continuation)) ->
  (traceGeneratorMap (IteratorForwardGenerator stage) origin = Just next,
    (probe : EffectState name key value world) -> traceGeneratorMap (IteratorYieldedGenerator stage origin) probe = undo probe)
observedIteratorMaps (StageFromAdvance ne ke actor tag checked hit fiber found remaining acc view life step rest reach)
  origin next undo continuation yielded = rewrite yielded in (Refl, \_ => Refl)
