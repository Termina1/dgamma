module DGamma.R256SplitLegacyAppend

import DGamma.Calculus
import DGamma.CP5O19OriginalBlockClassSpike

%default total
%unbound_implicits off

||| Split semantic evidence at the given native append, preserving all indices.
public export
0 r256SplitLegacyAppend :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {first, cut, final : SystemState name key value world error} ->
  (front : Transitions first cut) -> (back : Transitions cut final) ->
  LegacyActorOnly actor (appendTransitions front back) ->
  (LegacyActorOnly actor front, LegacyActorOnly actor back)
r256SplitLegacyAppend NoTransitions suffix legacy = (LegacyActorEnd, legacy)
r256SplitLegacyAppend (MoreTransitions step rest) suffix (LegacyActorStep _ _ life owned tail) =
  case r256SplitLegacyAppend rest suffix tail of
    (before, after) => (LegacyActorStep step rest life owned before, after)
r256SplitLegacyAppend (MoreTransitions step rest) suffix (LegacyActorYield _ _ inserted tail) =
  case r256SplitLegacyAppend rest suffix tail of
    (before, after) => (LegacyActorYield step rest inserted before, after)
