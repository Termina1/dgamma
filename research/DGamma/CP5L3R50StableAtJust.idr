module DGamma.CP5L3R50StableAtJust

import DGamma.Calculus
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Rewrite the observed `Just` equation in the original stability premise
||| before introducing the witness. The reduced premise is exactly the
||| defined branch of Equation 55.
public export
0 l3r50StableAtJust :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {actor : name} ->
  (keyEq : DecEq key) -> (stage : IteratorStage name key world error value actor trace) ->
  (move : PartialEffectMap name key value world) ->
  (source, next : EffectState name key value world) ->
  move source = Just next -> IteratorOutcomeStableUnder keyEq stage move source ->
  IteratorOutcomeAgreement name key value world error keyEq
    (iteratorStageOutcome stage next) (iteratorStageOutcome stage source)
l3r50StableAtJust keyEq stage move source next defined =
  rewrite defined in \stable => stable
