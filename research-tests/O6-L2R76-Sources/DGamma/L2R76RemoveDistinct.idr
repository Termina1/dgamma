module DGamma.L2R76RemoveDistinct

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
import DGamma.L2R76FourCutRetired

%default total
%unbound_implicits off

||| The crossed Child5 is still present where the moved Root is fresh.
||| Name distinctness is forced by the reached cut, not separately assumed.
export
0 removeDistinct : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  Not (5 = passageRoot (reachedPassage actual))
removeDistinct {actual} middle same = absurd
  (trans (sym (fourCutRetired actual (mixedCut middle)))
    (trans (cong (\n => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} n (registry (segmentState (mixedCut middle)))) same) (mixedAbsent middle)))
