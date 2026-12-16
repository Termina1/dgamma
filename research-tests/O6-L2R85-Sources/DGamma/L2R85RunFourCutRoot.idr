module DGamma.L2R85RunFourCutRoot

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72AttemptRootInsert
import DGamma.L2R72EliminateRootTrial
import DGamma.L2R72RootInsertTrial
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R85FourCutFresh
import DGamma.L2R85FourCutCheckedRoot

%default total
%unbound_implicits off

||| Use the existing Root trial just once at the real cut. Keep its actual
||| target, excluding both refusals with independently proved equations.
export
runFourCutRoot :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} (passageRoot (reachedPassage actual)) (registry (segmentState cut)) = Nothing,
     checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
       (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
       (segmentState cut) = Just (OInsertTag, next)))
runFourCutRoot actual cut = eliminateRootTrial {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
  {root = passageRoot (reachedPassage actual)} {comp = passageComponent (reachedPassage actual)} {before = segmentState cut}
  (\_ => Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
       {value = \_ => Unit} (passageRoot (reachedPassage actual)) (registry (segmentState cut)) = Nothing,
     checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
       (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
       (segmentState cut) = Just (OInsertTag, next))))
  (\_, found => void (absurd (trans (sym found) (fourCutFresh actual cut))))
  (\_, refused => void (absurd (trans (sym (snapshotChecked (fourCutCheckedRoot actual cut))) refused)))
  (\next, absent, positive => Element next (absent, positive))
  (attemptRootInsert (fst fixtureDictionaries) (snd fixtureDictionaries)
    (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (segmentState cut))
