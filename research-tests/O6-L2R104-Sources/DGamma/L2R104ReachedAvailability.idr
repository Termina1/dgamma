module DGamma.L2R104ReachedAvailability

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R104RecoverAvailability
import DGamma.L2R104AppendAvailability
import DGamma.L2R104SpliceAvailability

%default total
%unbound_implicits off

||| Produce a runtime production witness for the exact reached tape, using
||| the old pre-birth witness up to the cut and retaining the known packet
||| and suffix endpoints. Only their missing interior states are evaluated.
export
reachedAvailability : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
  {0 birth : LocatedActionOccurrence (OInsert root Root moving) original} -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) -> (run : RelocatedTape birth cut) ->
  DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth) ->
  DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (reachedWholeTape cut run)
reachedAvailability {birth} cut run prior = assemble (removalState (physicalPacket (relocatedPacket run)))
  (suffixDestination (relocatedSuffix run)) (reachedSegment (physicalPacket (relocatedPacket run))) (suffixTape (relocatedSuffix run))
  where
    assemble : (middle, final : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (packet : Transitions (cutState cut) middle) -> (replay : Transitions middle final) ->
      DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit)
        (appendTransitions (cutPrefix cut) (appendTransitions packet replay))
    assemble middle final packet replay =
      spliceAvailability (cutPrefix cut) (cutSuffix cut) (appendTransitions packet replay)
        (replace {p = \tape => DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} (sym (cutSplit cut)) prior)
        (appendAvailability packet replay
          (recoverAvailability (cutState cut) middle packet) (recoverAvailability middle final replay))
