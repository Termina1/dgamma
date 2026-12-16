module DGamma.L2R84BeginStructuralRank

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
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79OldBeginRead
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79FourthBeginGeometry
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R81MixedTwoQuietExtension
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R77RankedNativeLex
import DGamma.L2R79BeginPrefixCount
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R84RankAtMixedEarlyBirth

%default total
%unbound_implicits off

||| Descend at the physical Begin crossing and its shared prefix catalog.
||| The admitted anchor is read at the actual earlier mixed occurrence;
||| no separately checked rank, phase, or primitive leg is required.
export
0 beginStructuralRank :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (one : MixedPacketRead actual FZ) -> (two : MixedPacketRead actual (FS FZ)) ->
  (three : MixedPacketRead actual (FS (FS FZ))) ->
  (twoRetained : RetainedFinish (mixedCoreRest two)) -> (oneRetained : RetainedBeginFinish (mixedCoreRest one)) ->
  RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail two) (mixedPacketTrail one) root
    (length (scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one))))
beginStructuralRank {actual} admitted one two three twoRetained oneRetained =
  case oldBeginRead actual (mixedCut one) (mixedCut two) of
    (edge ** (link, label, _)) => replace {p = ranking} (movedRootExact actual)
      (rankAtMixedEarlyBirth admitted one (fourthBeginGeometry two one twoRetained oneRetained edge link label)
        (segmentLeft (mixedCut one)) Refl (beginPrefixCount actual (mixedCut one))
        (mixedTwoQuietExtension three two twoRetained) (mixedYieldQuietExtension one oneRetained)
        (beginPrefixTrail actual (mixedCut one)) (mixedPacketTrail two) nonBirth)
  where
    0 ranking : Nat -> Type
    ranking selected = RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail two) (mixedPacketTrail one) selected
      (length (scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one))))

    0 nonBirth : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
      Not (LBegin 2 = OInsert actor Root component)
    nonBirth _ _ Refl impossible
