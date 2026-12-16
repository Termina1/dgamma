module DGamma.L2R97NativeFinishAt

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R71FinishPlan
import DGamma.L2R90ChildRootFrame
import DGamma.L2R97FinishReplayReadback

%default total
%unbound_implicits off

||| Owner2's actual opened row is shared. The Finish data is indexed by
||| that row, the source/after of the original edge, and the fresh replay
||| edge's independently observed source and target.
public export
record NativeFinishAt (ne : DecEq Nat) (ke : DecEq Bool) (root : Nat)
    (moving, child : Component Bool (\_ => Unit) Unit String)
    (old, oldAfter, current, next : SystemState Nat Bool (\_ => Unit) Unit String)
    (row : Fiber Nat Bool (\_ => Unit) Unit String) where
  constructor MkNativeFinishAt
  0 originalFinish : checkedApplyAction @{ne} @{ke} (LAdvance 2) old = Just (LFinishTag, oldAfter)
  0 oldOpened : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    2 (registry old) = Just row
  0 reachedOpened : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    2 (registry current) = Just row
  0 originalFinishPlan : FinishPlan ne ke 2 (worldState old) (registry old) row oldAfter
  0 finishReplayReadback : FinishReplayReadback originalFinishPlan current next
  0 checkedFinishReplay : checkedApplyAction @{ne} @{ke} (LAdvance 2) current = Just (LFinishTag, next)
  0 finishSuccessorFrame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) oldAfter next
  0 finishTargetValid : registryWellFormed @{ne} @{ke} next = True
