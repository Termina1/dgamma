module DGamma.L2R104RelocationFollowup

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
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
import DGamma.L2R104ReachedContinuation

%default total
%unbound_implicits off

||| Only a successful first relocation has a follow-up. Every first-stop
||| arm is still present in the enclosing pair's original R103 value.
public export
RelocationFollowup : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 original : Transitions a z} -> {0 slot : Nat} ->
  PhysicalDiscoveryResult ne ke original slot -> Type
RelocationFollowup ne ke (CandidateTried _ hit five _ (Right (Element run _))) = ReachedContinuation ne ke hit five run
RelocationFollowup ne ke (CandidateTried _ _ _ _ (Left _)) = Unit
RelocationFollowup ne ke (OrdinalOutside _) = Unit
RelocationFollowup ne ke (NotRootAtOrdinal _ _) = Unit
RelocationFollowup ne ke (PrefixTooShort _ _) = Unit
RelocationFollowup ne ke (GuardRefused _ _ _ _) = Unit
