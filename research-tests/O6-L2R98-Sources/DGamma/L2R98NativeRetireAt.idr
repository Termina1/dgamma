module DGamma.L2R98NativeRetireAt

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| Readback of one reached Retire under the original Retire decisions.
||| The row comes from the two actual source lookups, and its actual
||| replacement is kept as the head of the ordered successor frame.
public export
record NativeRetireAt (ne : DecEq Nat) (ke : DecEq Bool) (root : Nat)
    (moving : Component Bool (\_ => Unit) Unit String)
    (row : Fiber Nat Bool (\_ => Unit) Unit String)
    (old, oldAfter, current, next : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkNativeRetireAt
  0 originalRetire : checkedApplyAction @{ne} @{ke} (ORetire 5) old = Just (ORetireTag, oldAfter)
  0 originalRetireRow : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry old) = Just row
  0 reachedRetireRow : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry current) = Just row
  0 checkedRetireReplay : checkedApplyAction @{ne} @{ke} (ORetire 5) current = Just (ORetireTag, next)
  0 retireSuccessorFrame : ChildRootFrame root moving (retireFiber row) oldAfter next
  0 retireTargetValid : registryWellFormed @{ne} @{ke} next = True
