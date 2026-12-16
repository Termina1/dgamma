module DGamma.L2R78FinishPrefixTrail

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R78FinishPairPrefix

%default total
%unbound_implicits off

||| Executable prior catalog source: this is precisely finishPairPrefix,
||| using its two existing native trails rather than an erased reification.
export
finishPrefixTrail : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS FZ)) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (finishPairPrefix actual cut)
finishPrefixTrail actual cut = appendAvailability (passagePrefixTrail (reachedPassage actual)) (segmentLeftTrail cut)
