module DGamma.L2R101ChildCoreReads

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Source observations paired with the literal five cells of one tape.
||| The two Owner2 rows are observed independently, not assumed equal.
public export
record ChildCoreReads (observer : DecEq Nat) (child : Component Bool (\_ => Unit) Unit String)
    {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} (0 tape : Transitions a z) where
  constructor SawChildCore
  0 beforeBegin : SystemState Nat Bool (\_ => Unit) Unit String
  0 beforeFinish : SystemState Nat Bool (\_ => Unit) Unit String
  0 beforeRetire : SystemState Nat Bool (\_ => Unit) Unit String
  0 beforeRemove : SystemState Nat Bool (\_ => Unit) Unit String
  0 childInsertCell : Transition a beforeBegin
  0 beginCell : Transition beforeBegin beforeFinish
  0 finishCell : Transition beforeFinish beforeRetire
  0 retireCell : Transition beforeRetire beforeRemove
  0 removeCell : Transition beforeRemove z
  0 coreCellSplit : MoreTransitions childInsertCell (MoreTransitions beginCell (MoreTransitions finishCell
    (MoreTransitions retireCell (MoreTransitions removeCell NoTransitions)))) = tape
  0 quietLabels : (transitionAction childInsertCell = OInsert 5 (ChildOf 2) child,
    transitionAction beginCell = LBegin 2, transitionAction finishCell = LAdvance 2,
    transitionAction retireCell = ORetire 5, transitionAction removeCell = ORemove 5)
  0 ownerBeforeBegin : Fiber Nat Bool (\_ => Unit) Unit String
  0 ownerBeforeFinish : Fiber Nat Bool (\_ => Unit) Unit String
  0 beginOwnerRead : lookupFiber @{observer} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    2 (registry beforeBegin) = Just ownerBeforeBegin
  0 finishOwnerRead : lookupFiber @{observer} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    2 (registry beforeFinish) = Just ownerBeforeFinish
  0 beginChildRead : lookupFiber @{observer} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry beforeBegin) = Just (freshFiber child (ChildOf 2))
  0 finishChildRead : lookupFiber @{observer} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry beforeFinish) = Just (freshFiber child (ChildOf 2))
  0 retireChildRead : lookupFiber @{observer} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry beforeRetire) = Just (freshFiber child (ChildOf 2))
  0 removeChildRead : lookupFiber @{observer} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry beforeRemove) = Just (retireFiber (freshFiber child (ChildOf 2)))
