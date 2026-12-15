module DGamma.L2R78TwoCutOpenedRow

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
import DGamma.L2R78OpenedBeginRow

%default total
%unbound_implicits off

||| Transport the actual Begin target's owner observation to the physical
||| count-two boundary identified by the original native residual.
export
0 twoCutOpenedRow : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (cut : MixedPacketCut actual (FS FZ)) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries}
    {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry (segmentState cut)) = Just row)
twoCutOpenedRow actual cut = case openedBeginRow (oldFamily actual 1) (oldFamily actual 2)
  (beginEdge (passageOldPacket (reachedPassage actual))) of
  (row ** found) => (row ** replace
    {p = \state => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} 2 (registry state) = Just row}
    (sym (mkDPairInjectiveFst (twoCutResidual actual cut))) found)
