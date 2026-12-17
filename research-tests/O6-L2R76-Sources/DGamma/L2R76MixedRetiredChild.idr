module DGamma.L2R76MixedRetiredChild

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R71InactiveInsertFrame
import DGamma.L2R76FourCutRetired
import DGamma.L2R76RemoveDistinct

%default total
%unbound_implicits off

||| The real early Root is inactive/fresh, so its native insertion leaves
||| Child5's retired row unchanged at the actual mixed Remove source.
export
0 mixedRetiredChild : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 5 (registry (mixedInserted middle)) =
  Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))
mixedRetiredChild {actual} middle = trans (fst (snd (inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries)
  5 (passageRoot (reachedPassage actual)) (removeDistinct middle) Root (passageComponent (reachedPassage actual))
  (segmentState (mixedCut middle)) (mixedInserted middle) (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))
  (mixedRootCheck middle)))) (fourCutRetired actual (mixedCut middle))
