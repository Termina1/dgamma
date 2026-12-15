module DGamma.R256PrependObstruction

import DGamma.Calculus
import DGamma.CP3
import DGamma.R256LegacyObstruction

%default total
%unbound_implicits off

||| Extend the obstruction's authentic prefix by the given native edge.
public export
0 r256PrependObstruction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, final : SystemState name key value world error} ->
  (step : Transition first middle) -> {rest : Transitions middle final} ->
  R256LegacyObstruction rest -> R256LegacyObstruction (MoreTransitions step rest)
r256PrependObstruction step (R256BlockedAt action
    (MkLocatedActionOccurrence before after earlier edge later labelled split) rejected) =
  R256BlockedAt action (MkLocatedActionOccurrence before after (MoreTransitions step earlier) edge later
    labelled (cong (MoreTransitions step) split)) rejected
