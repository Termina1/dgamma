module DGamma.L2R97NativeBeginAt

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| Readbacks at both actual Begin boundaries. The same opened owner row
||| is installed on both legs; the original view is an indexed plan, not
||| a fixture parameter or a view chosen at the replay destination.
public export
record NativeBeginAt (ne : DecEq Nat) (ke : DecEq Bool) (root : Nat)
    (moving, child : Component Bool (\_ => Unit) Unit String)
    (old, oldAfter, current, next : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkNativeBeginAt
  0 originalBegin : checkedApplyAction @{ne} @{ke} (LBegin 2) old = Just (LBeginTag, oldAfter)
  0 originalOwner : Fiber Nat Bool (\_ => Unit) Unit String
  0 ownerOnOriginal : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    2 (registry old) = Just originalOwner
  0 originalBeginPlan : ForeignBeginPlanView Nat Bool Unit String (\_ => Unit) ne ke 2
    (worldState old) (registry old) originalOwner LBeginTag oldAfter
  0 openedOwner : Fiber Nat Bool (\_ => Unit) Unit String
  0 openedOnOriginal : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    2 (registry oldAfter) = Just openedOwner
  0 openedOnReplay : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    2 (registry next) = Just openedOwner
  0 checkedBeginReplay : checkedApplyAction @{ne} @{ke} (LBegin 2) current = Just (LBeginTag, next)
  0 beginSuccessorFrame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) oldAfter next
  0 beginTargetValid : registryWellFormed @{ne} @{ke} next = True
