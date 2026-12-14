module DGamma.R247InspectRootControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Validate the actual tail of an ordered bundle after its birth(s),
||| reading each reached row and independently checking roster membership.
||| This controls-only scanner rejects further insertions and lifecycle;
||| it never extends the supplied history itself.
public export
0 r247InspectRootControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {owner : name} ->
  {first, coreEnd, start, end : SystemState name key value world error} ->
  {core : Transitions first coreEnd} -> (roots : List name) ->
  (tape : Transitions start end) -> Maybe (OrderedForcedRootBundle nameEq owner core roots tape)
r247InspectRootControls nameEq roots NoTransitions = Just ForcedBundleEnd
r247InspectRootControls {name} {key} {world} {error} {value} nameEq {owner} {start} {core} roots (MoreTransitions edge rest) =
  case r247InspectRootControls nameEq {owner} {core} roots rest of
    Nothing => Nothing
    Just tail => classify (transitionAction edge) Refl tail
  where
    0 control : (selected : name) ->
      (accept : (fiber : Fiber name key value world error) -> Elem selected roots ->
        lookupFiber @{nameEq} selected (registry start) = Just fiber -> fiberParent fiber = Root ->
        OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest)) ->
      Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
    control selected accept = case isElem @{nameEq} selected roots of
      No _ => Nothing
      Yes member => observed member (lookupFiber @{nameEq} selected (registry start)) Refl
        where
          0 observed : Elem selected roots -> (row : Maybe (Fiber name key value world error)) ->
            lookupFiber @{nameEq} selected (registry start) = row ->
            Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
          observed member Nothing absent = Nothing
          observed member (Just fiber) found = parent (fiberParent fiber) Refl
            where
              0 parent : (observed : Parent name) -> fiberParent fiber = observed ->
                Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
              parent Root exact = Just (accept fiber member found exact)
              parent (ChildOf _) _ = Nothing

    0 classify : (observed : Action name key value world error) -> transitionAction edge = observed ->
      OrderedForcedRootBundle nameEq owner core roots rest ->
      Maybe (OrderedForcedRootBundle nameEq owner core roots (MoreTransitions edge rest))
    classify (ORetire selected) exact tail = control selected (\fiber, bundled, found, parent =>
      ForcedBundleRetire selected fiber edge rest bundled found parent exact tail)
    classify (ORemove selected) exact tail = control selected (\fiber, bundled, found, parent =>
      ForcedBundleRemove selected fiber edge rest bundled found parent exact tail)
    classify _ _ _ = Nothing
