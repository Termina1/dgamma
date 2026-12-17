module DGamma.R256ObstructionExcludesLegacy

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R256LegacyHeadExcluded
import DGamma.R256LegacyObstruction
import DGamma.R256SplitLegacyAppend

%default total
%unbound_implicits off

||| Refutation at the supplied occurrence, by splitting at its own cut.
public export
0 r256ObstructionExcludesLegacy :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  R256LegacyObstruction body -> Not (LegacyActorOnly actor body)
r256ObstructionExcludesLegacy {actor} (R256BlockedAt action
    (MkLocatedActionOccurrence _ _ earlier edge later labelled split) rejected) legacy =
  r256LegacyHeadExcluded action labelled rejected
    (snd (r256SplitLegacyAppend earlier (MoreTransitions edge later)
      (replace {p = LegacyActorOnly actor} (sym split) legacy)))
