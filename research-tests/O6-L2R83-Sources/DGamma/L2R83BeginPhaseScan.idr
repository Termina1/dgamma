module DGamma.L2R83BeginPhaseScan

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
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79OldBeginRead
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79FourthBeginGeometry
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R81MixedTwoQuietExtension
import DGamma.L2R83PassagePhaseFromShortQuiet

%default total
%unbound_implicits off

||| Read back the original Begin bridge and transfer phase acceptance from
||| k=1 to the actual k=2 replay. The k=3 read is used only to certify the
||| quiet k=2 continuation; no phase or rank premise at either is needed.
export
0 beginPhaseScan :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (one : MixedPacketRead actual FZ) -> (two : MixedPacketRead actual (FS FZ)) ->
  (three : MixedPacketRead actual (FS (FS FZ))) ->
  (twoRetained : RetainedFinish (mixedCoreRest two)) -> (oneRetained : RetainedBeginFinish (mixedCoreRest one)) ->
  (0 checked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail one) = True) ->
  phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail two) = True
beginPhaseScan {actual} one two three twoRetained oneRetained checked =
  case oldBeginRead actual (mixedCut one) (mixedCut two) of
    (edge ** (link, label, _)) => passagePhaseFromShortQuiet (fourthBeginGeometry two one twoRetained oneRetained edge link label)
      (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut one)) Refl
      (mixedTwoQuietExtension three two twoRetained) (mixedYieldQuietExtension one oneRetained)
      (mixedPacketTrail two) (mixedPacketTrail one) nonBirth checked
  where
    0 nonBirth : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
      Not (LBegin 2 = OInsert actor Root component)
    nonBirth _ _ Refl impossible
