module DGamma.L2R104DiscoverWithFollowup

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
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
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103CandidateExecution
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R103DiscoverCertifiedRelocation
import DGamma.L2R104ReachedContinuation
import DGamma.L2R104RelocationFollowup
import DGamma.L2R104ContinueAfterRelocation

%default total
%unbound_implicits off

||| Run the first discovery once. Keep its exact result (including the
||| untouched certificate on success), and only then try the next slot on
||| the exact returned tape. Both discoveries retain their typed stops.
export
discoverWithFollowup : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (original : Transitions a z) ->
  DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) original -> (slot : Nat) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  (0 valid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) initialName initialKey original) ->
  (first : PhysicalDiscoveryResult ne ke original slot ** RelocationFollowup ne ke first)
discoverWithFollowup ne ke original trail slot {initialName} {initialKey} valid unique =
  retain (discoverCertifiedRelocation ne ke original trail slot {initialName} {initialKey} valid unique)
  where
    advanceFirst : (first : PhysicalDiscoveryResult ne ke original slot) -> RelocationFollowup ne ke first
    advanceFirst (CandidateTried _ hit five _ (Right (Element run evidence))) =
      continueAfterRelocation ne ke slot hit five run (fst (fst (snd evidence))) {initialName} {initialKey} valid unique
    advanceFirst (CandidateTried _ _ _ _ (Left _)) = ()
    advanceFirst (OrdinalOutside _) = ()
    advanceFirst (NotRootAtOrdinal _ _) = ()
    advanceFirst (PrefixTooShort _ _) = ()
    advanceFirst (GuardRefused _ _ _ _) = ()

    retain : (result : PhysicalDiscoveryResult ne ke original slot) ->
      (first : PhysicalDiscoveryResult ne ke original slot ** RelocationFollowup ne ke first)
    retain result = (result ** advanceFirst result)
