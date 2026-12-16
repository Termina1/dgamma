module DGamma.L2R83RetirePhaseScan

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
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
import DGamma.L2R83PassagePhaseFromShortQuiet

%default total
%unbound_implicits off

||| Use the checked Retire neighbors and their actual Remove sources to
||| transfer all phase checks from reached k=3 to reached k=4.
export
0 retirePhaseScan :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (three : MixedPacketRead actual (FS (FS FZ))) -> (four : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (0 checked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail three) = True) ->
  phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail four) = True
retirePhaseScan {actual} three four checked =
  passagePhaseFromShortQuiet (secondRetireGeometry (readRetireNeighbors four three))
    (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut three)) Refl
    (mixedFourQuietExtension four) (mixedThreeQuietExtension four three)
    (mixedPacketTrail four) (mixedPacketTrail three) nonBirth checked
  where
    0 nonBirth : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
      Not (ORetire 5 = OInsert actor Root component)
    nonBirth _ _ Refl impossible
