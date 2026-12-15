module DGamma.L2R84RetireStructuralRank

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
import DGamma.L2R77RetireNeighbors
import DGamma.L2R77ReadRetireNeighbors
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77SecondRetireGeometry
import DGamma.L2R81MixedThreeQuietExtension
import DGamma.L2R81MixedFourQuietExtension
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RetirePrefixCount
import DGamma.L2R77RetirePrefixTrail
import DGamma.L2R84RankAtMixedEarlyBirth

%default total
%unbound_implicits off

||| Descend at the physical Retire crossing and its shared prefix catalog.
||| The admitted anchor is read at the actual earlier mixed occurrence;
||| no separately checked rank, phase, or primitive leg is required.
export
0 retireStructuralRank :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (three : MixedPacketRead actual (FS (FS FZ))) -> (four : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail four) (mixedPacketTrail three) root
    (length (scanRootCatalog 0 (retirePrefixTrail actual (mixedCut three))))
retireStructuralRank {actual} admitted three four = replace {p = ranking} (movedRootExact actual)
  (rankAtMixedEarlyBirth admitted three (secondRetireGeometry (readRetireNeighbors four three))
    (segmentLeft (mixedCut three)) Refl (retirePrefixCount actual (mixedCut three))
    (mixedFourQuietExtension four) (mixedThreeQuietExtension four three)
    (retirePrefixTrail actual (mixedCut three)) (mixedPacketTrail four) nonBirth)
  where
    0 ranking : Nat -> Type
    ranking selected = RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail four) (mixedPacketTrail three) selected
      (length (scanRootCatalog 0 (retirePrefixTrail actual (mixedCut three))))

    0 nonBirth : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
      Not (ORetire 5 = OInsert actor Root component)
    nonBirth _ _ Refl impossible
