module DGamma.L2R77ThreeCutChildFresh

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
import DGamma.L2R77ThreeCutResidual

%default total
%unbound_implicits off

||| The cut's own registry contains the actual fresh ChildOf 2 row at the
||| input of the authentic native Retire, not a row read from a tag.
export
0 threeCutChildFresh : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS FZ))) ->
  lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (registry (segmentState cut)) =
  Just (freshFiber (smallComponent False) (ChildOf 2))
threeCutChildFresh actual cut = replace
  {p = \before => lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (registry before) = Just (freshFiber (smallComponent False) (ChildOf 2))}
  (sym (mkDPairInjectiveFst (threeCutResidual actual cut))) (retireSource (passageOldPacket (reachedPassage actual)))
