module DGamma.L2R79BeginRootDistinct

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
import DGamma.L2R79OneCutOwner

%default total
%unbound_implicits off

||| Freshness at the successful k=1 Root cannot coincide with the actor
||| present at that exact original pre-Begin boundary.
export
0 beginRootDistinct : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  Not (passageRoot (reachedPassage actual) = 2)
beginRootDistinct {actual} one same = case oneCutOwner actual (mixedCut one) of
  (row ** found) => case trans (sym found) (replace
    {p = \name => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} name (registry (segmentState (mixedCut one))) = Nothing}
    same (mixedAbsent one)) of Refl impossible
