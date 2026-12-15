module DGamma.L2R78FinishRootDistinct

import Data.DPair
import Data.Fin
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R78TwoCutResidual
import DGamma.L2R75MixedPacketRead
import DGamma.L2R78TwoCutOpenedRow

%default total
%unbound_implicits off

||| Freshness at the successful k=2 Root cannot coincide with the actor
||| actually opened by the original Begin at that same boundary.
export
0 finishRootDistinct : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (two : MixedPacketRead actual (FS FZ)) ->
  Not (passageRoot (reachedPassage actual) = 2)
finishRootDistinct {actual} two same = case twoCutOpenedRow actual (mixedCut two) of
  (row ** found) => case trans (sym found) (replace
    {p = \name => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} name (registry (segmentState (mixedCut two))) = Nothing}
    same (mixedAbsent two)) of Refl impossible
