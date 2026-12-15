module DGamma.R256LegacyTail

import DGamma.Calculus
import DGamma.CP5O19OriginalBlockClassSpike

%default total
%unbound_implicits off

public export
0 r256LegacyTail :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {first, middle, final : SystemState name key value world error} ->
  {step : Transition first middle} -> {rest : Transitions middle final} ->
  LegacyActorOnly actor (MoreTransitions step rest) -> LegacyActorOnly actor rest
r256LegacyTail (LegacyActorStep _ _ _ _ tail) = tail
r256LegacyTail (LegacyActorYield _ _ _ tail) = tail
