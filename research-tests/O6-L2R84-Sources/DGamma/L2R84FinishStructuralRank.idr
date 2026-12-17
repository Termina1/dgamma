module DGamma.L2R84FinishStructuralRank

import Data.DPair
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
import DGamma.L2R18NativePassage
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78ReadFinishNeighbors
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78RetainedFinish
import DGamma.L2R78ThirdFinishGeometry
import DGamma.L2R81MixedTwoQuietExtension
import DGamma.L2R81MixedThreeQuietExtension
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R77RankedNativeLex
import DGamma.L2R78FinishPrefixCount
import DGamma.L2R78FinishPrefixTrail
import DGamma.L2R84RankAtMixedEarlyBirth

%default total
%unbound_implicits off

||| Descend at the physical Finish crossing and its shared prefix catalog.
||| The admitted anchor is read at the actual earlier mixed occurrence;
||| no separately checked rank, phase, or primitive leg is required.
export
0 finishStructuralRank :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (two : MixedPacketRead actual (FS FZ)) -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  (four : MixedPacketRead actual (FS (FS (FS FZ)))) -> (twoRetained : RetainedFinish (mixedCoreRest two)) ->
  RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail three) (mixedPacketTrail two) root
    (length (scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two))))
finishStructuralRank {actual} admitted two three four twoRetained = replace {p = ranking} (movedRootExact actual)
  (rankAtMixedEarlyBirth admitted two (thirdFinishGeometry (readFinishNeighbors three two))
    (segmentLeft (mixedCut two)) Refl (finishPrefixCount actual (mixedCut two))
    (mixedThreeQuietExtension four three) (mixedTwoQuietExtension three two twoRetained)
    (finishPrefixTrail actual (mixedCut two)) (mixedPacketTrail three) nonBirth)
  where
    0 ranking : Nat -> Type
    ranking selected = RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail three) (mixedPacketTrail two) selected
      (length (scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two))))

    0 nonBirth : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
      Not (LAdvance 2 = OInsert actor Root component)
    nonBirth _ _ Refl impossible
