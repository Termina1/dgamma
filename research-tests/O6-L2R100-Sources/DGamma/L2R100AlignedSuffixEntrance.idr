module DGamma.L2R100AlignedSuffixEntrance

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R18ReleaseInterval
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix

%default total
%unbound_implicits off

||| The original suffix starts after its actual late Root; the reached
||| suffix starts after its actual Remove. These two entrances coincide
||| in physical ordinal, not in intensional state identity.
export
0 alignedSuffixEntrance : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 root : Nat} -> {0 comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) original) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (run : RelocatedTape birth cut) ->
  transitionCount (appendTransitions (beforeActionOccurrence birth) (MoreTransitions (locatedTransition birth) NoTransitions)) =
  transitionCount (appendTransitions (cutPrefix cut) (reachedSegment (physicalPacket (relocatedPacket run))))
alignedSuffixEntrance birth {ordinal} cut run =
  trans (releaseAppendCount (beforeActionOccurrence birth) (MoreTransitions (locatedTransition birth) NoTransitions))
    (trans (cong (+ 1) (lateRootOrdinal run))
      (trans (sym (plusAssociative ordinal 5 1)) (sym (reachedTailStarts run))))
