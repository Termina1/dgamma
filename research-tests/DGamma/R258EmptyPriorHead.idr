module DGamma.R258EmptyPriorHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258ForcedHead
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Root Retire/Remove are real head cases for a continued bundle, but
||| neither can be the first cell of the owning block's empty history.
public export
0 r258EmptyPriorHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {coreStart, coreEnd, first, next, final : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} ->
  {step : Transition first next} -> {rest : Transitions next final} ->
  R258ForcedHead nameEq owner core [] step rest ->
  (root : name ** component : Component key value world error **
    (transitionAction step = OInsert root Root component,
     AttachedReason nameEq owner core [] component,
     OrderedForcedRootBundle nameEq owner core [root] rest))
r258EmptyPriorHead (R258InsertHead root component action reason tail) =
  (root ** component ** (action, reason, tail))
r258EmptyPriorHead (R258RetireHead _ _ member _ _ _ _) = void (uninhabited member)
r258EmptyPriorHead (R258RemoveHead _ _ member _ _ _ _) = void (uninhabited member)
