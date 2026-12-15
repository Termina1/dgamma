module DGamma.L2R78FinishCatalogPlacement

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R23GroupRanks
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78FinishPrefixTrail
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77RetirePrefixTrail

%default total
%unbound_implicits off

||| Exact selected occurrences, with the entire ordered prior catalog on
||| each neighboring tape. These are not first-name membership proofs.
public export
record FinishCatalogPlacement
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  {actual : RestoredPassage run root comp newEnd}
  (three : MixedPacketRead actual (FS (FS FZ))) (two : MixedPacketRead actual (FS FZ)) where
  constructor MkFinishCatalogPlacement
  0 lateBirthSlot : locatedActionOrdinal (mixedRootOccurrence three) = S (transitionCount (finishPairPrefix actual (mixedCut two)))
  0 earlyBirthSlot : locatedActionOrdinal (mixedRootOccurrence two) = transitionCount (finishPairPrefix actual (mixedCut two))
  0 lateBirthMember : Elem (MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence three))
    (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))) (scanRootCatalog 0 (mixedPacketTrail three))
  0 earlyBirthMember : Elem (MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence two))
    (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))) (scanRootCatalog 0 (mixedPacketTrail two))
  0 lateBirthPrior : earlierInCatalog lateBirthMember = scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two))
  0 earlyBirthPrior : earlierInCatalog earlyBirthMember = scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two))
  0 previousLegPrior : scanRootCatalog 0 (retirePrefixTrail actual (mixedCut three)) = scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two))
