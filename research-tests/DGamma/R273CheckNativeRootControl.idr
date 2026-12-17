module DGamma.R273CheckNativeRootControl

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Prefix a native control only after a same-bundle birth and an actual
||| Root lookup at the control's own cut. The tail has the same ledger.
public export
0 r273CheckNativeRootControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {owner : name} ->
  {first, coreEnd, before, after, end : SystemState name key value world error} ->
  {core : Transitions first coreEnd} -> (roots : List name) -> (edge : Transition before after) -> (rest : Transitions after end) ->
  OrderedForcedRootBundle nameEq owner core roots rest ->
  Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
r273CheckNativeRootControl {name} {key} {world} {error} {value} nameEq {owner} {before} {core} roots edge rest tail =
  classify (transitionAction edge) Refl
  where
    0 checkRow : (root : name) ->
      ((fiber : Fiber name key value world error) -> Elem root roots -> lookupFiber @{nameEq} root (registry before) = Just fiber ->
        fiberParent fiber = Root -> OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest)) ->
      Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
    checkRow root accept = case isElem @{nameEq} root roots of
      No _ => Nothing
      Yes member => observed member (lookupFiber @{nameEq} root (registry before)) Refl
        where
          0 observed : Elem root roots -> (row : Maybe (Fiber name key value world error)) ->
            lookupFiber @{nameEq} root (registry before) = row ->
            Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
          observed _ Nothing _ = Nothing
          observed member (Just fiber) found = inspectParent (fiberParent fiber) Refl
            where
              0 inspectParent : (parent : Parent name) -> fiberParent fiber = parent ->
                Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
              inspectParent Root exact = Just (accept fiber member found exact)
              inspectParent (ChildOf _) _ = Nothing

    0 classify : (action : Action name key value world error) -> transitionAction edge = action ->
      Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
    classify (ORetire root) exact = checkRow root (\fiber, member, found, parent =>
      ForcedBundleRetire root fiber edge rest member found parent exact tail)
    classify (ORemove root) exact = checkRow root (\fiber, member, found, parent =>
      ForcedBundleRemove root fiber edge rest member found parent exact tail)
    classify _ _ = Nothing
