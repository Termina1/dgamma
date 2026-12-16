module DGamma.L2R103DiscoverCertifiedRelocation

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R3ForcedClosure
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100OriginalSuffixRefusal
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R102RunCertifiedRelocation
import DGamma.L2R103NativeEdgeAt
import DGamma.L2R103IsRootInsert
import DGamma.L2R103RootBirthAt
import DGamma.L2R103ReadRootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103LocateFiveBeforeBirth
import DGamma.L2R103OriginalGuardRefusal
import DGamma.L2R103OriginalGuardsPassed
import DGamma.L2R103CheckOriginalGuards
import DGamma.L2R103CandidateExecution
import DGamma.L2R103PhysicalDiscoveryResult

%default total
%unbound_implicits off

||| Discover one candidate from a physical ordinal of the original checked
||| tape. After the two actual source guards pass, return the single R102
||| execution verbatim. Initial validity and global insertion uniqueness are
||| still assumptions; the uniqueness field does not depend on dictionaries.
export
discoverCertifiedRelocation : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (original : Transitions a z) ->
  DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) original -> (slot : Nat) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) initialName initialKey original) ->
  PhysicalDiscoveryResult ne ke original slot
discoverCertifiedRelocation ne ke original trail slot {initialName} {initialKey} initialValid unique =
  case readRootBirthAt original trail slot of
    Left (Left beyond) => OrdinalOutside beyond
    Left (Right (Element other negative)) => NotRootAtOrdinal other negative
    Right hit => case locateFiveBeforeBirth hit of
      Left short => PrefixTooShort hit short
      Right five => atCandidate hit five
  where
    0 uniqueForEdge : (hit : RootBirthAt original slot) ->
      UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
        (fst (packetEdgeDictionaries (locatedTransition (rootOccurrence hit))))
        (snd (packetEdgeDictionaries (locatedTransition (rootOccurrence hit)))) original
    uniqueForEdge hit = MkUniqueRawNameInsertions (uniqueInsertionPosition unique)

    execute : (hit : RootBirthAt original slot) -> (five : FiveBeforeBirth hit) ->
      (0 passed : OriginalGuardsPassed ne ke original (locatedActionOrdinal (rootOccurrence hit))) ->
      CandidateExecution ne ke hit five
    execute hit five passed = runCertifiedRelocation ne ke original
      {root = birthRoot hit} {comp = birthComponent hit} (rootOccurrence hit)
      {ordinal = predecessorOrdinal five} (observedCut five) (preBirthTrail hit)
      {initialName} {initialKey} initialValid
      (uniqueForEdge hit)
      (originalForced passed) (originalPhaseAccepted passed)

    atCandidate : (hit : RootBirthAt original slot) -> FiveBeforeBirth hit -> PhysicalDiscoveryResult ne ke original slot
    atCandidate hit five = case checkOriginalGuards ne ke original trail hit of
      Left refused => GuardRefused original hit five refused
      Right passed => CandidateTried original hit five passed (execute hit five passed)
