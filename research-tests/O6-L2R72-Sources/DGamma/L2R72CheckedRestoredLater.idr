module DGamma.L2R72CheckedRestoredLater

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RecheckRestoredPhases
import DGamma.L2R72RescanLaterRoot
import DGamma.L2R72RestoredMovedBirth
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RootScanRead

%default total
%unbound_implicits off

||| Executable handoff: recheck the full actual tape, reject earlier/equal
||| positions, then read the genuine later Root (if present). The positive
||| branch retains the whole-tape check. No lexicographic descent is claimed.
export
checkedRestoredLater : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (slot : Nat) ->
  Either (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True))
    (Either (Not (LT (locatedActionOrdinal (restoredMovedBirth (oldFamily actual) (newFamily actual) (reachedPassage actual))) slot))
      (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True,
       Maybe (RootScanRead (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) slot)))
checkedRestoredLater actual slot = case recheckRestoredPhases actual of
  No failed => Left failed
  Yes checked => case isLTE (S (locatedActionOrdinal (restoredMovedBirth (oldFamily actual) (newFamily actual) (reachedPassage actual)))) slot of
    No notLater => Right (Left notLater)
    Yes later => Right (Right (checked, rescanLaterRoot actual slot later))
