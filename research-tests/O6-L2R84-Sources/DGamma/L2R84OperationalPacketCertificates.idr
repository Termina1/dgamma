module DGamma.L2R84OperationalPacketCertificates

import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RemovePrefixTrail
import DGamma.L2R77RetirePrefixTrail
import DGamma.L2R78FinishPrefixTrail
import DGamma.L2R78FinishCatalogPlacement
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79BeginCatalogPlacement

%default total
%unbound_implicits off

||| Erased certificates on the original/restored endpoints and the four
||| provided operational tapes, with the exact native rank for every leg.
||| Preserve the two explicit legacy placement certificates as well.
public export
record OperationalPacketCertificates
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  {actual : RestoredPassage run root comp newEnd}
  (operational : (slot : Fin 4) -> MixedPacketRead actual slot) where
  constructor MkOperationalPacketCertificates
  0 originalPhaseFamily : TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
  0 restoredPhaseFamily : TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
  0 mixedPhaseFamilies : (slot : Fin 4) ->
    TapePhaseEvidence (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (operational slot))
  0 removeStructural : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (originalMacroTrail actual) (mixedPacketTrail (operational (FS (FS (FS FZ))))) root
    (length (scanRootCatalog 0 (removePrefixTrail actual (mixedCut (operational (FS (FS (FS FZ))))))))
  0 retireStructural : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (mixedPacketTrail (operational (FS (FS (FS FZ))))) (mixedPacketTrail (operational (FS (FS FZ)))) root
    (length (scanRootCatalog 0 (retirePrefixTrail actual (mixedCut (operational (FS (FS FZ)))))))
  0 finishStructural : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (mixedPacketTrail (operational (FS (FS FZ)))) (mixedPacketTrail (operational (FS FZ))) root
    (length (scanRootCatalog 0 (finishPrefixTrail actual (mixedCut (operational (FS FZ))))))
  0 beginStructural : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (mixedPacketTrail (operational (FS FZ))) (mixedPacketTrail (operational FZ)) root
    (length (scanRootCatalog 0 (beginPrefixTrail actual (mixedCut (operational FZ)))))
  0 yieldStructural : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries)
    (mixedPacketTrail (operational FZ)) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root
    (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))
  0 finishPlacement : FinishCatalogPlacement (operational (FS (FS FZ))) (operational (FS FZ))
  0 beginPlacement : BeginCatalogPlacement (operational (FS FZ)) (operational FZ)
