module DGamma.L2R98NativeRemoveAt

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R98RootOnlyFrame

%default total
%unbound_implicits off

||| The original and reached Remove are checked with the original edge's
||| decisions. Keep both source observations and the ordered endpoint.
public export
record NativeRemoveAt (ne : DecEq Nat) (ke : DecEq Bool) (root : Nat)
    (moving, child : Component Bool (\_ => Unit) Unit String)
    (old, oldAfter, current, next : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkNativeRemoveAt
  0 originalRemove : checkedApplyAction @{ne} @{ke} (ORemove 5) old = Just (ORemoveTag, oldAfter)
  0 originalRemoveRow : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry old) = Just (retireFiber (freshFiber child (ChildOf 2)))
  0 reachedRemoveRow : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry current) = Just (retireFiber (freshFiber child (ChildOf 2)))
  0 originalChildless : hasChild @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry old) = False
  0 reachedChildless : hasChild @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry current) = False
  0 checkedRemoveReplay : checkedApplyAction @{ne} @{ke} (ORemove 5) current = Just (ORemoveTag, next)
  0 removeSuccessorFrame : RootOnlyFrame root moving oldAfter next
  0 removeTargetValid : registryWellFormed @{ne} @{ke} next = True
