module DGamma.L2R18QuietPacketFixture

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Num
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5Extensional
import DGamma.L2R8ContiguityStates
import DGamma.L2R9ContiguityPackets
import DGamma.L2R9RestoredPackets
import DGamma.L2R10OrdinalData
import DGamma.L2R11CorePackets
import DGamma.L2R12PacketContiguity
import DGamma.L2R12PacketFixture
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R18PacketLifecycle
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Native old/restored endpoint proof from the quiet entry lookup, actual
||| checked packets, and native one-edge suffix. Neither the old four shape
||| inhabitants nor an endpoint relation is a construction input.
export
0 quietFixturePacketEndpoints : RegistryExtensional Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (contiguityState 7) (contiguityState 17)
quietFixturePacketEndpoints = packetWholeEndpointsFromLocalSquare contiguityState
  (\ordinal => contiguityState (11 + ordinal)) fixturePacketPassage
  (quietWholeTransportFromPacket contiguityState (\ordinal => contiguityState (11 + ordinal))
    fixturePacketPassage Refl (contiguityState 6) (fst contiguityOriginalLast)
    (MoreTransitions (Fired {before = contiguityState 6} {afterState = contiguityState 7}
      (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (smallComponent False))
      OInsertTag (snd contiguityOriginalLast)) NoTransitions)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (contiguityState 6)
      (Fired {before = contiguityState 6} {afterState = contiguityState 7} (fst fixtureDictionaries)
        (snd fixtureDictionaries) (OInsert 4 Root (smallComponent False)) OInsertTag (snd contiguityOriginalLast))
      NoTransitions (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd (contiguityState 7))) Refl
    (SuffixFramesRoot 4 (smallComponent False) (snd contiguityOriginalLast)
      (restoredEdge16 contiguityRestoredLast) Refl Refl SuffixFramesEnd))
