module DGamma.L2R76RemovePairPrefix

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

%default total
%unbound_implicits off

||| Retain the exact pre-core tape and four physical core edges; do not
||| replay this prefix on either side of the swap.
public export
removePairPrefix : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS (FS FZ)))) -> Transitions first (segmentState cut)
removePairPrefix actual cut = appendTransitions (passagePrefix (reachedPassage actual)) (segmentLeft cut)
