module DGamma.R258RestoreForcedHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R258ForcedHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Rebuild the ordered constructor at the same native edge and suffix.
||| This inverts the representation change, not the execution's movement.
public export
0 r258RestoreForcedHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} -> {prior : List name} ->
  {coreStart, coreEnd, first, next, final : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} ->
  (step : Transition first next) -> (rest : Transitions next final) ->
  R258ForcedHead nameEq owner core prior step rest ->
  OrderedForcedRootBundle nameEq owner core prior (MoreTransitions step rest)
r258RestoreForcedHead step rest (R258InsertHead root component action reason tail) =
  ForcedBundleInsert root component step rest action reason tail
r258RestoreForcedHead step rest (R258RetireHead root fiber member found parent action tail) =
  ForcedBundleRetire root fiber step rest member found parent action tail
r258RestoreForcedHead step rest (R258RemoveHead root fiber member found parent action tail) =
  ForcedBundleRemove root fiber step rest member found parent action tail
