module DGamma.L2R75MixedPacketTrail

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R8NativeWords

%default total
%unbound_implicits off

||| Source-aware trail for the exact mixed order, with the Root observed
||| at its own checked source. No scanner evidence from the endpoints is reused.
public export
mixedPacketTrail :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
  (middle : MixedPacketRead actual slot) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (mixedPacketTape middle)
mixedPacketTrail {actual} middle = appendAvailability
  (appendAvailability (passagePrefixTrail (reachedPassage actual)) (segmentLeftTrail (mixedCut middle)))
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (segmentState (mixedCut middle))
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag (mixedRootCheck middle))
    (appendTransitions (replayedTape (mixedCoreRest middle)) (replayedTape (mixedSuffix middle)))
    (appendAvailability (replayedTrail (mixedCoreRest middle)) (replayedTrail (mixedSuffix middle))))
