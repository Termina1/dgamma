module DGamma.L2R76FourCutRetired

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76FourCutRemove

%default total
%unbound_implicits off

||| The cut's own registry contains the same retired ChildOf 2 row as the
||| input of the authentic native Remove, not a row read from a tag.
export
0 fourCutRetired : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (registry (segmentState cut)) =
  Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))
fourCutRetired actual cut = replace
  {p = \before => lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (registry before) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))}
  (sym (mkDPairInjectiveFst (fourCutRemove actual cut))) (removeSource (passageOldPacket (reachedPassage actual)))
