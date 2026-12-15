module DGamma.R256InspectForcedHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.R256LegacyObstruction
import DGamma.R256YieldShape
import Decidable.Equality

%default total
%unbound_implicits off

||| Locate the first native edge of the supplied nonempty forced bundle.
public export
0 r256InspectForcedHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} -> {prior : List name} ->
  {first, cut, start, middle, final : SystemState name key value world error} ->
  {core : Transitions first cut} -> {step : Transition start middle} -> {rest : Transitions middle final} ->
  OrderedForcedRootBundle nameEq actor core prior (MoreTransitions step rest) ->
  R256LegacyObstruction (MoreTransitions step rest)
r256InspectForcedHead (ForcedBundleInsert root component step rest action _ _) =
  R256BlockedAt (OInsert root Root component) (MkLocatedActionOccurrence _ _ NoTransitions step rest action Refl) Refl
r256InspectForcedHead (ForcedBundleRetire root _ step rest _ _ _ action _) =
  R256BlockedAt (ORetire root) (MkLocatedActionOccurrence _ _ NoTransitions step rest action Refl) Refl
r256InspectForcedHead (ForcedBundleRemove root _ step rest _ _ _ action _) =
  R256BlockedAt (ORemove root) (MkLocatedActionOccurrence _ _ NoTransitions step rest action Refl) Refl
