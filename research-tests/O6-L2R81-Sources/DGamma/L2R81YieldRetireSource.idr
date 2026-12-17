module DGamma.L2R81YieldRetireSource

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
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
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80YieldRootDistinct
import DGamma.L2R80YieldFinishedRows
import DGamma.L2R80YieldOrderQueries

%default total
%unbound_implicits off

||| Read the mixed Retire's own child row, using opposite ordered heads
||| and the restored Retire source observation; not equal registries.
export
0 yieldRetireSource :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 5 (registry (retainedFinished recorded)) = Just (freshFiber (smallComponent False) (ChildOf 2))
yieldRetireSource {actual} one recorded = case yieldFinishedRows one recorded of
  (base ** (leftRows, rightRows)) => case yieldOrderQueries (fst fixtureDictionaries) (snd fixtureDictionaries)
    (passageRoot (reachedPassage actual)) 5 (yieldRootDistinct one) Root (ChildOf 2)
    (passageComponent (reachedPassage actual)) (smallComponent False) base
    (registry (retainedFinished recorded)) (registry (newFamily actual 3)) leftRows rightRows of
      (reads, _, _) => trans (sym (reads 5)) (retireSource (passageNewPacket (reachedPassage actual)))
