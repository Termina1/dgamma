module DGamma.L2R100RelocatedTape

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100ReplayedSuffix

%default total
%unbound_implicits off

||| One original cut, one reached packet, and the actual replay of the
||| original post-birth tail. Every physical assertion refers to this splice.
public export
record RelocatedTape {0 first, final : SystemState Nat Bool (\_ => Unit) Unit String}
    {0 original : Transitions first final} {0 root : Nat} {0 moving : Component Bool (\_ => Unit) Unit String}
    (0 birth : LocatedActionOccurrence (OInsert root Root moving) original) {0 ordinal : Nat}
    (0 cut : PhysicalCut (beforeActionOccurrence birth) ordinal) where
  constructor MkRelocatedTape
  relocatedChild : Component Bool (\_ => Unit) Unit String
  relocatedPacket : ExternalPacketTape (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) root moving relocatedChild (cutSuffix cut) (locatedTransition birth)
  relocatedSuffix : ReplayedSuffix (afterActionOccurrence birth) (removalState (physicalPacket relocatedPacket))
  0 originalSplice : appendTransitions (cutPrefix cut)
    (appendTransitions (cutSuffix cut) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))) = original
  0 lateRootOrdinal : locatedActionOrdinal birth = ordinal + 5
  0 reachedRootSite : LocatedActionOccurrence (OInsert root Root moving)
    (appendTransitions (cutPrefix cut) (appendTransitions (reachedSegment (physicalPacket relocatedPacket)) (suffixTape relocatedSuffix)))
  0 reachedRemoveSite : LocatedActionOccurrence (ORemove 5)
    (appendTransitions (cutPrefix cut) (appendTransitions (reachedSegment (physicalPacket relocatedPacket)) (suffixTape relocatedSuffix)))
  0 reachedRootOrdinal : locatedActionOrdinal reachedRootSite = ordinal
  0 reachedRemoveOrdinal : locatedActionOrdinal reachedRemoveSite = ordinal + 5
  0 reachedTailStarts : transitionCount (appendTransitions (cutPrefix cut) (reachedSegment (physicalPacket relocatedPacket))) = ordinal + 6
  0 relocatedExternal : (observe : DecEq Nat) -> SameExternalOrchestration observe original
    (appendTransitions (cutPrefix cut) (appendTransitions (reachedSegment (physicalPacket relocatedPacket)) (suffixTape relocatedSuffix)))
