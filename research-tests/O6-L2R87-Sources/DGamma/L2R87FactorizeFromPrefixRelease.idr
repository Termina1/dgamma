module DGamma.L2R87FactorizeFromPrefixRelease

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R87FactorizeFromRestoredAnchor
import DGamma.L2R87ReadRestoredReleaseAnchor
import DGamma.L2R87RestoredPrefixRelease

%default total
%unbound_implicits off

||| On the original actor2/Child5 restoration with a real prefix release,
||| construct macro admission and its five legs. The restored all-row
||| scanner remains a premise; there is no separate original recheck or
||| supplied selected-anchor number.
export
factorizeFromPrefixRelease :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 license : RestoredPrefixRelease actual) ->
  (0 checked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True) ->
  (admitted : AnchoredPacketMacro actual ** PacketPrimitiveFactorization actual admitted)
factorizeFromPrefixRelease actual license checked = case readRestoredReleaseAnchor actual license of
  Element anchor anchored => factorizeFromRestoredAnchor actual anchor anchored checked
