module DGamma.L2R71PacketContiguity

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R71PacketSquare

%default total
%unbound_implicits off

||| Preserve the authenticated packet grammar, physical core movement and
||| whole endpoint relation for the inherited Root/Retire suffix. This is
||| restoration evidence for this passage, not a phase-transport theorem.
export
0 packetContiguity : (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {initial, oldFinal, newFinal : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates initial oldFinal newFinal) ->
  (lateState : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 lateChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert (passageRoot passage) Root (passageComponent passage)) (oldStates 5) = Just (OInsertTag, lateState)) ->
  (oldRemainder : Transitions lateState oldFinal) ->
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) oldRemainder) ->
  (0 split : MoreTransitions
    (Fired {before = oldStates 5} {afterState = lateState} (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag lateChecked)
    oldRemainder = passageOldSuffix passage) ->
  (0 frames : NativeSuffixFrames (fst fixtureDictionaries) (snd fixtureDictionaries) oldRemainder (passageNewSuffix passage)) ->
  PacketContiguityResult initial oldFinal newFinal
    (passageRoot passage) (passageComponent passage) (passageSuffixWord passage)
packetContiguity oldStates newStates passage lateState lateChecked oldRemainder oldTrail split frames =
  coreContiguityFromLocalSquareFrames oldStates newStates passage
    (packetSquare oldStates newStates passage lateState lateChecked oldRemainder oldTrail split frames)
