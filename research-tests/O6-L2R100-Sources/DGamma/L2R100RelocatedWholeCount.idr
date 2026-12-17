module DGamma.L2R100RelocatedWholeCount

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R18ReleaseInterval
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100AlignedSuffixEntrance
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix

%default total
%unbound_implicits off

||| Same physical end ordinal follows from equal suffix entrances and
||| exactly one reached edge for each admitted suffix request.
export
0 relocatedWholeCount : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) original) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (run : RelocatedTape birth cut) ->
  transitionCount original = transitionCount (reachedWholeTape cut run)
relocatedWholeCount {original} birth cut run =
  trans (cong transitionCount (sym (actionOccurrenceDecomposition birth)))
    (trans (cong transitionCount (sym (appendTransitionsAssociative (beforeActionOccurrence birth)
        (MoreTransitions (locatedTransition birth) NoTransitions) (afterActionOccurrence birth))))
      (trans (releaseAppendCount (appendTransitions (beforeActionOccurrence birth)
          (MoreTransitions (locatedTransition birth) NoTransitions)) (afterActionOccurrence birth))
        (trans (cong (+ transitionCount (afterActionOccurrence birth)) (alignedSuffixEntrance birth cut run))
          (trans (cong (transitionCount (appendTransitions (cutPrefix cut) packet) +) (suffixSameCount (relocatedSuffix run)))
            (trans (sym (releaseAppendCount (appendTransitions (cutPrefix cut) packet) replay))
              (cong transitionCount (appendTransitionsAssociative (cutPrefix cut) packet replay)))))))
  where
    0 packet : Transitions (cutState cut) (removalState (physicalPacket (relocatedPacket run)))
    packet = reachedSegment (physicalPacket (relocatedPacket run))

    0 replay : Transitions (removalState (physicalPacket (relocatedPacket run))) (suffixDestination (relocatedSuffix run))
    replay = suffixTape (relocatedSuffix run)
