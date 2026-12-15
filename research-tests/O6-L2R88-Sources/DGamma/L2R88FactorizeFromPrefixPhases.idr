module DGamma.L2R88FactorizeFromPrefixPhases

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74NewQuietExtension
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R87FactorizeFromPrefixRelease
import DGamma.L2R87RestoredPrefixRelease
import DGamma.L2R88PrefixAttainedPhases
import DGamma.L2R88QuietPhaseScanFromPrefix

%default total
%unbound_implicits off

||| On the restricted R72 packet, replace the restored all-row scanner
||| premise with prefix event guards at the maxima of its actual catalog.
||| Retain R87's independent, genuine release license for macro admission.
export
factorizeFromPrefixPhases :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 license : RestoredPrefixRelease actual) ->
  (0 phases : PrefixAttainedPhases (fst fixtureDictionaries) (snd fixtureDictionaries)
    (passagePrefixTrail (reachedPassage actual))
    (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)))) ->
  (admitted : AnchoredPacketMacro actual ** PacketPrimitiveFactorization actual admitted)
factorizeFromPrefixPhases actual license phases = factorizeFromPrefixRelease actual license
  (quietPhaseScanFromPrefix (newQuietExtension actual) (passagePrefixTrail (reachedPassage actual))
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) phases)
