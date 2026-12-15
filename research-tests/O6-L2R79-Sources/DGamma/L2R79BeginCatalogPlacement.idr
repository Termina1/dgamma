module DGamma.L2R79BeginCatalogPlacement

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

import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginPrefixTrail

%default total
%unbound_implicits off

||| Exact selected occurrences, with the entire ordered prior catalog on
||| each neighboring tape. These are not first-name membership proofs.
public export
record BeginCatalogPlacement
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {run : Transitions first oldEnd} {root : Nat} {comp : Component Bool (\_ => Unit) Unit String}
  {actual : RestoredPassage run root comp newEnd}
  (two : MixedPacketRead actual (FS FZ)) (one : MixedPacketRead actual FZ) where
  constructor MkBeginCatalogPlacement
  0 lateBirthSlot : locatedActionOrdinal (mixedRootOccurrence two) = S (transitionCount (beginPairPrefix actual (mixedCut one)))
  0 earlyBirthSlot : locatedActionOrdinal (mixedRootOccurrence one) = transitionCount (beginPairPrefix actual (mixedCut one))
  0 lateBirthMember : Elem (MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence two))
    (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))) (scanRootCatalog 0 (mixedPacketTrail two))
  0 earlyBirthMember : Elem (MkRootCatalogEntry (locatedActionOrdinal (mixedRootOccurrence one))
    (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))) (scanRootCatalog 0 (mixedPacketTrail one))
  0 lateBirthPrior : earlierInCatalog lateBirthMember = scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one))
  0 earlyBirthPrior : earlierInCatalog earlyBirthMember = scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one))
  0 previousLegPrior : scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two)) = scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one))
