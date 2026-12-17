module DGamma.L2R104ReachedContinuation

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
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103PhysicalDiscoveryResult

%default total
%unbound_implicits off

||| Follow-up on exactly the first successful tape. At S slot keep the
||| entire R103 result: the next ordinal may be outside, a non-Root, or a
||| candidate with its own structural/forcing/phase checks and exact result.
public export
record ReachedContinuation {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String}
    {0 original : Transitions a z} {0 slot : Nat} (ne : DecEq Nat) (ke : DecEq Bool)
    (0 hit : RootBirthAt original slot) (0 five : FiveBeforeBirth hit)
    (0 run : RelocatedTape (rootOccurrence hit) (observedCut five)) where
  constructor MkReachedContinuation
  continuationTrail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (reachedWholeTape (observedCut five) run)
  0 physicalCountPreserved : transitionCount original = transitionCount (reachedWholeTape (observedCut five) run)
  0 childSite : LocatedActionOccurrence (OInsert 5 (ChildOf 2) (relocatedChild run)) (reachedWholeTape (observedCut five) run)
  0 childSiteOrdinal : locatedActionOrdinal childSite = predecessorOrdinal five + 1
  0 nextTailEntrance : transitionCount (appendTransitions (cutPrefix (observedCut five))
    (reachedSegment (physicalPacket (relocatedPacket run)))) = S slot
  nextDiscovery : PhysicalDiscoveryResult ne ke (reachedWholeTape (observedCut five) run) (S slot)
