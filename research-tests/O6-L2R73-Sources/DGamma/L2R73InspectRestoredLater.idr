module DGamma.L2R73InspectRestoredLater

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
import DGamma.L2R72CheckedRestoredLater
import DGamma.L2R73CheckedLaterAnchor
import DGamma.L2R73InspectRootAnchor
import DGamma.L2R72RestoredMovedBirth
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RootScanRead

%default total
%unbound_implicits off

||| Direct consumer of C25, not a second restore, fabricated trail, or
||| freely chosen seed. Keep its three refusal levels, including absence of
||| a Root at an otherwise accepted later slot; then inspect the real anchor.
export
inspectRestoredLater : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (slot : Nat) ->
  Either (Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True))
    (Either (Not (LT (locatedActionOrdinal (restoredMovedBirth (oldFamily actual) (newFamily actual) (reachedPassage actual))) slot))
      (Maybe (CheckedLaterAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
        (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) slot)))
inspectRestoredLater actual slot = case checkedRestoredLater actual slot of
  Left failed => Left failed
  Right (Left notLater) => Right (Left notLater)
  Right (Right (checked, Nothing)) => Right (Right Nothing)
  Right (Right (checked, Just query)) => Right (Right (Just
    (inspectRootAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
      (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) checked query)))
