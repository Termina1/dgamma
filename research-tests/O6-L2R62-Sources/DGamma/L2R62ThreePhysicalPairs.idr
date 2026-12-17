module DGamma.L2R62ThreePhysicalPairs

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Three actually adjacent Begin/Finish pairs, with shared junctions and
||| exactly the original physical six edges. A list of owners or of slot
||| numbers alone does not produce this telescope.
public export
record ThreePhysicalPairs {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (a, b, c : name)
  {first, last : SystemState name key value world error} (trace : Transitions first last) where
  constructor MkThreePhysicalPairs
  firstOpen, firstFinish, secondOpen, secondFinish, thirdOpen : SystemState name key value world error
  0 firstBeginChecked : checkedApplyAction @{ne} @{ke} (LBegin a) first = Just (LBeginTag, firstOpen)
  0 firstFinishChecked : checkedApplyAction @{ne} @{ke} (LAdvance a) firstOpen = Just (LFinishTag, firstFinish)
  0 secondBeginChecked : checkedApplyAction @{ne} @{ke} (LBegin b) firstFinish = Just (LBeginTag, secondOpen)
  0 secondFinishChecked : checkedApplyAction @{ne} @{ke} (LAdvance b) secondOpen = Just (LFinishTag, secondFinish)
  0 thirdBeginChecked : checkedApplyAction @{ne} @{ke} (LBegin c) secondFinish = Just (LBeginTag, thirdOpen)
  0 thirdFinishChecked : checkedApplyAction @{ne} @{ke} (LAdvance c) thirdOpen = Just (LFinishTag, last)
  0 allPhysical : trace =
    MoreTransitions (Fired {before = first} {afterState = firstOpen} ne ke (LBegin a) LBeginTag firstBeginChecked)
      (MoreTransitions (Fired {before = firstOpen} {afterState = firstFinish} ne ke (LAdvance a) LFinishTag firstFinishChecked)
        (MoreTransitions (Fired {before = firstFinish} {afterState = secondOpen} ne ke (LBegin b) LBeginTag secondBeginChecked)
          (MoreTransitions (Fired {before = secondOpen} {afterState = secondFinish} ne ke (LAdvance b) LFinishTag secondFinishChecked)
            (MoreTransitions (Fired {before = secondFinish} {afterState = thirdOpen} ne ke (LBegin c) LBeginTag thirdBeginChecked)
              (MoreTransitions (Fired {before = thirdOpen} {afterState = last} ne ke (LAdvance c) LFinishTag thirdFinishChecked) NoTransitions)))))
