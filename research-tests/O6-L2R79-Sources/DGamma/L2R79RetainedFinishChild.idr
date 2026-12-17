module DGamma.L2R79RetainedFinishChild

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R78RetainedFinish
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78ReadFinishNeighbors
import DGamma.L2R78FinishRetireSources
import DGamma.L2R78WidthFirstFinishCheck

%default total
%unbound_implicits off

||| Reuse the previous leg's actual Child5 observation on this same
||| k=2 replay. Both readbacks of its Finish target use its retained check.
export
0 retainedFinishChild :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (three : MixedPacketRead actual (FS (FS FZ))) -> (two : MixedPacketRead actual (FS FZ)) ->
  (left : RetainedFinish (mixedCoreRest two)) ->
  lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry (retainedAfter left)) = Just (freshFiber (smallComponent False) (ChildOf 2))
retainedFinishChild three two left = readOn (readFinishNeighbors three two)
  where
    0 readOn : FinishNeighbors three two ->
      lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        5 (registry (retainedAfter left)) = Just (freshFiber (smallComponent False) (ChildOf 2))
    readOn neighbors = replace
      {p = \state => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        5 (registry state) = Just (freshFiber (smallComponent False) (ChildOf 2))}
      (cong snd (justInjective (trans (sym (widthFirstFinishCheck neighbors left)) (retainedFinishCheck left))))
      (snd (finishRetireSources neighbors left))
