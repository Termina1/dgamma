module DGamma.L2R65OwnerFinished

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R65ChildBirth

%default total
%unbound_implicits off

||| Native owner Finish on the positive child branch, with a precise
||| committed False read at that evaluator source and actual Active row.
public export
record OwnerFinished {opened : SystemState Nat Bool (\_ => Unit) Unit String}
  (birth : ChildBirth opened) where
  constructor MkOwnerFinished
  finishEnd : SystemState Nat Bool (\_ => Unit) Unit String
  0 ownerFinished : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LAdvance 6) (childBorn birth) = Just (LFinishTag, finishEnd)
  0 committedAtFinish : resolveCommittedValues {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} @{snd fixtureDictionaries} [False] (ProviderView 5 EmptyView) (registry (childBorn birth)) =
      Just (OneDepValue () NoDepValues)
  activeOwnerRow : Fiber Nat Bool (\_ => Unit) Unit String
  0 ownerReached : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 6 (registry finishEnd) = Just activeOwnerRow
  0 ownerIsActive : isActive (fiberLifecycle activeOwnerRow) = True
  0 childAfterFinish : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 7 (registry finishEnd) = Just (freshFiber (anchorComponent True) (ChildOf 6))
  0 leafAfterFinish : hasChild {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 7 (registry finishEnd) = False
  0 providerAfterFinish : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (registry finishEnd) = lookupFiber @{fst fixtureDictionaries} 5 (registry opened)
