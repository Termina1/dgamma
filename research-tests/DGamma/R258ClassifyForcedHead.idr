module DGamma.R258ClassifyForcedHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R258ForcedHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the supplied grammar at the actual nonempty spine; do not infer
||| attachment from an action word or discard the suffix's ordered grammar.
public export
0 r258ClassifyForcedHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} -> {prior : List name} ->
  {coreStart, coreEnd, first, next, final : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} ->
  {step : Transition first next} -> {rest : Transitions next final} ->
  OrderedForcedRootBundle nameEq owner core prior (MoreTransitions step rest) ->
  R258ForcedHead nameEq owner core prior step rest
r258ClassifyForcedHead (ForcedBundleInsert root component _ _ action reason tail) =
  R258InsertHead root component action reason tail
r258ClassifyForcedHead (ForcedBundleRetire root fiber _ _ member found parent action tail) =
  R258RetireHead root fiber member found parent action tail
r258ClassifyForcedHead (ForcedBundleRemove root fiber _ _ member found parent action tail) =
  R258RemoveHead root fiber member found parent action tail
