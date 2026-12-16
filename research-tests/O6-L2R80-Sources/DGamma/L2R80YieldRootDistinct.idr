module DGamma.L2R80YieldRootDistinct

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72CheckedInsertedRow
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75MixedPacketRead
import DGamma.L2R80OldYieldCheck

%default total
%unbound_implicits off

||| Child 5 is already present at exactly the cut where k=1 Root is fresh.
export
0 yieldRootDistinct :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  Not (passageRoot (reachedPassage actual) = 5)
yieldRootDistinct {actual} one same = case trans (sym childFound) (replace
  {p = \name => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} name (registry (segmentState (mixedCut one))) = Nothing}
  same (mixedAbsent one)) of Refl impossible
  where
    0 childFound : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} 5 (registry (segmentState (mixedCut one))) =
      Just (freshFiber (smallComponent False) (ChildOf 2))
    childFound = checkedInsertedRow (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (ChildOf 2)
      (smallComponent False) (oldFamily actual 0) (segmentState (mixedCut one)) (oldYieldCheck actual (mixedCut one))
