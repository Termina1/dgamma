module DGamma.R256LegacyHeadExcluded

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R256LegacyHeadShape
import DGamma.R256YieldShape

%default total
%unbound_implicits off

||| The observed action is at this exact head, not merely in a projected word.
public export
0 r256LegacyHeadExcluded :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {first, middle, final : SystemState name key value world error} ->
  {step : Transition first middle} -> {rest : Transitions middle final} ->
  (action : Action name key value world error) -> transitionAction step = action ->
  (isLifecycleAction action || r256YieldShape action) = False ->
  Not (LegacyActorOnly actor (MoreTransitions step rest))
r256LegacyHeadExcluded action atHead rejected legacy =
  uninhabited (trans (sym (trans (cong (\event => isLifecycleAction event || r256YieldShape event) atHead)
    rejected)) (r256LegacyHeadShape legacy))
