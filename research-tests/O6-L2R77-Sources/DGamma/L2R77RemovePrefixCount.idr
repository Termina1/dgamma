module DGamma.L2R77RemovePrefixCount

import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import Data.DPair
import Data.Maybe
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R18ReleaseInterval

%default total
%unbound_implicits off

||| Native transition count, distinct from the number of root catalog rows.
export
0 removePrefixCount : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  transitionCount (removePairPrefix actual cut) = transitionCount (passagePrefix (reachedPassage actual)) + 4
removePrefixCount actual cut =
  trans (releaseAppendCount (passagePrefix (reachedPassage actual)) (segmentLeft cut))
    (cong (transitionCount (passagePrefix (reachedPassage actual)) +) (segmentOffset cut))
