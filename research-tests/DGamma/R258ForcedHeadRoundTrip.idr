module DGamma.R258ForcedHeadRoundTrip

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R258ClassifyForcedHead
import DGamma.R258ForcedHead
import DGamma.R258RestoreForcedHead
import Decidable.Equality

%default total
%unbound_implicits off

||| The classifier preserves the original grammar evidence, including
||| the exact tail after every insertion or control, not just its shape.
public export
0 r258ForcedHeadRoundTrip :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} -> {prior : List name} ->
  {coreStart, coreEnd, first, next, final : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} ->
  (step : Transition first next) -> (rest : Transitions next final) ->
  (ordered : OrderedForcedRootBundle nameEq owner core prior (MoreTransitions step rest)) ->
  r258RestoreForcedHead step rest (r258ClassifyForcedHead ordered) = ordered
r258ForcedHeadRoundTrip _ _ (ForcedBundleInsert _ _ _ _ _ _ _) = Refl
r258ForcedHeadRoundTrip _ _ (ForcedBundleRetire _ _ _ _ _ _ _ _ _) = Refl
r258ForcedHeadRoundTrip _ _ (ForcedBundleRemove _ _ _ _ _ _ _ _ _) = Refl
