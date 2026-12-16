module DGamma.L2R71PacketSquare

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
import DGamma.L2R14LocalSquareProduction
import DGamma.L2R63AttachedLifecycleShapeObligation
import DGamma.L2R71AttachedLifecycleShapes

%default total
%unbound_implicits off

||| Produce the local five-edge square on its actual states, and use the
||| inherited native Root/Retire suffix frames. Neither lifecycle shapes nor
||| endpoint equivalence is a hypothesis; suffix replay itself is still input.
export
0 packetSquare : (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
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
  PacketWholeEndpointTransport oldStates newStates passage
packetSquare oldStates newStates passage lateState lateChecked oldRemainder oldTrail split frames =
  packetWholeTransportFromActionShapes oldStates newStates passage lateState lateChecked oldRemainder oldTrail split frames
    (attachedLifecycleShapes oldStates newStates passage lateState lateChecked)
