module DGamma.CP5L3R14ObserveBirthAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R14RetirePlan
import Decidable.Equality

%default total
%unbound_implicits off

||| Snapshot the raw birth, its real source lookup, and only the coordinate
||| produced from the exact remaining suffix. Nonbirths contribute no row.
public export
0 l3r14ObserveBirthAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (nameEq : DecEq name) -> Transitions first end -> Nat ->
  Maybe (Action name key value world error, Maybe (Fiber name key value world error), Maybe Nat)
l3r14ObserveBirthAt nameEq NoTransitions site = Nothing
l3r14ObserveBirthAt {first} nameEq (MoreTransitions edge rest) Z =
  case transitionAction edge of
    OInsert child Root component => Just (OInsert child Root component, Nothing, Nothing)
    OInsert child (ChildOf parent) component => Just (OInsert child (ChildOf parent) component,
      lookupFiber @{nameEq} parent (registry first), l3r14RetirePlan nameEq parent child rest)
    _ => Nothing
l3r14ObserveBirthAt nameEq (MoreTransitions edge rest) (S site) = l3r14ObserveBirthAt nameEq rest site
