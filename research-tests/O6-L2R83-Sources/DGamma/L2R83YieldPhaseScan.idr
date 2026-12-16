module DGamma.L2R83YieldPhaseScan

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R18NativePassage
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74QuietExtension
import DGamma.L2R74NewQuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R79OneCutChildInsert
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80FifthYieldGeometry
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R83PassagePhaseScan

%default total
%unbound_implicits off

||| Use the literal restored k=0 scanner to certify the actual reached k=1
||| tape. The checked replay and retained Begin/Finish remain inputs, but
||| neither k=1 phase acceptance nor the linked first four legs is needed.
export
0 yieldPhaseScan :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (one : MixedPacketRead actual FZ) -> (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (0 checked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True) ->
  phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail one) = True
yieldPhaseScan {actual} one recorded checked = case oneCutChildInsert actual (mixedCut one) of
  (child ** (exact, label, _)) => passagePhaseScan (fifthYieldGeometry one recorded child exact label)
    (mixedYieldQuietExtension one recorded) (newQuietExtension actual) (passagePrefixTrail (reachedPassage actual))
    (mixedPacketTrail one) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    childNotRoot checked
  where
    0 childNotRoot : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
      Not (OInsert 5 (ChildOf 2) (smallComponent False) = OInsert actor Root component)
    childNotRoot actor component exact = apart (cong readParent exact)
      where
        0 readParent : Action Nat Bool (\_ => Unit) Unit String -> Parent Nat
        readParent (OInsert _ parent _) = parent
        readParent _ = Root

        0 apart : Not (ChildOf (the Nat 2) = Root)
        apart Refl impossible
