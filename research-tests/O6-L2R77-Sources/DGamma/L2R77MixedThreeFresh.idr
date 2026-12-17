module DGamma.L2R77MixedThreeFresh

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
import DGamma.L2R77ThreeCutChildFresh
import DGamma.L2R76RemoveDistinct

%default total
%unbound_implicits off

||| Child5 is still fresh at the actual new Retire source: the checked
||| earlier inactive Root insertion does not replace a distinct child.
export
0 mixedThreeFresh : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (four : MixedPacketRead actual (FS (FS (FS FZ)))) -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 5 (registry (mixedInserted three)) =
  Just (freshFiber (smallComponent False) (ChildOf 2))
mixedThreeFresh {actual} four three = trans (fst (snd (inactiveInsertFrame (fst fixtureDictionaries) (snd fixtureDictionaries)
  5 (passageRoot (reachedPassage actual)) (removeDistinct four) Root (passageComponent (reachedPassage actual))
  (segmentState (mixedCut three)) (mixedInserted three) (freshFiber (smallComponent False) (ChildOf 2))
  (mixedRootCheck three)))) (threeCutChildFresh actual (mixedCut three))
