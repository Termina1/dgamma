module DGamma.L2R83FinishPhaseScan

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
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78ReadFinishNeighbors
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78RetainedFinish
import DGamma.L2R78ThirdFinishGeometry
import DGamma.L2R81MixedTwoQuietExtension
import DGamma.L2R81MixedThreeQuietExtension
import DGamma.L2R83PassagePhaseFromShortQuiet

%default total
%unbound_implicits off

||| Use the checked Finish neighbors to transfer all phase checks from
||| k=2 to the reached k=3 tape. The k=4 read supplies the actual quietness
||| frame for k=3; the operational replays are not regenerated.
export
0 finishPhaseScan :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (two : MixedPacketRead actual (FS FZ)) -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  (four : MixedPacketRead actual (FS (FS (FS FZ)))) -> (twoRetained : RetainedFinish (mixedCoreRest two)) ->
  (0 checked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail two) = True) ->
  phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail three) = True
finishPhaseScan {actual} two three four twoRetained checked =
  passagePhaseFromShortQuiet (thirdFinishGeometry (readFinishNeighbors three two))
    (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut two)) Refl
    (mixedThreeQuietExtension four three) (mixedTwoQuietExtension three two twoRetained)
    (mixedPacketTrail three) (mixedPacketTrail two) nonBirth checked
  where
    0 nonBirth : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
      Not (LAdvance 2 = OInsert actor Root component)
    nonBirth _ _ Refl impossible
