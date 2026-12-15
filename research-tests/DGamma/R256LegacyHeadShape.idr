module DGamma.R256LegacyHeadShape

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R256YieldShape

%default total
%unbound_implicits off

||| Inspect the real first edge of the indexed semantic-legacy spine.
public export
0 r256LegacyHeadShape :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {first, middle, final : SystemState name key value world error} ->
  {step : Transition first middle} -> {rest : Transitions middle final} ->
  LegacyActorOnly actor (MoreTransitions step rest) ->
  (isLifecycleAction (transitionAction step) || r256YieldShape (transitionAction step)) = True
r256LegacyHeadShape (LegacyActorStep _ _ life _ _) = rewrite life in Refl
r256LegacyHeadShape (LegacyActorYield _ _ inserted _) = rewrite inserted in Refl
