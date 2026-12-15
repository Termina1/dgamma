module DGamma.R256ForcedHeadExcluded

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R256LegacyHeadExcluded
import DGamma.R256YieldShape
import Decidable.Equality

%default total
%unbound_implicits off

||| All authentic nonempty same-bundle heads are outside the legacy spine.
||| Keep the real prior-roots index even in the control cases.
public export
0 r256ForcedHeadExcluded :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} -> {prior : List name} ->
  {first, cut, start, middle, final : SystemState name key value world error} ->
  {core : Transitions first cut} -> {step : Transition start middle} -> {rest : Transitions middle final} ->
  OrderedForcedRootBundle nameEq actor core prior (MoreTransitions step rest) ->
  Not (LegacyActorOnly actor (MoreTransitions step rest))
r256ForcedHeadExcluded (ForcedBundleInsert root component _ _ inserted _ _) =
  r256LegacyHeadExcluded (OInsert root Root component) inserted Refl
r256ForcedHeadExcluded (ForcedBundleRetire root _ _ _ _ _ _ action _) =
  r256LegacyHeadExcluded (ORetire root) action Refl
r256ForcedHeadExcluded (ForcedBundleRemove root _ _ _ _ _ _ action _) =
  r256LegacyHeadExcluded (ORemove root) action Refl
