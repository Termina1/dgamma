module DGamma.L2R105RejectedDiscovery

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
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100OriginalSuffixRefusal
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R103NativeEdgeAt
import DGamma.L2R103IsRootInsert
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103OriginalGuardRefusal
import DGamma.L2R103OriginalGuardsPassed
import DGamma.L2R103CandidateExecution
import DGamma.L2R103PhysicalDiscoveryResult

%default total
%unbound_implicits off

||| Erased classification of a literal R103 first stop. The actual
||| non-success result itself, including its reason, is retained separately.
public export
RejectedDiscovery : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 original : Transitions a z} -> {0 slot : Nat} ->
  {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> PhysicalDiscoveryResult ne ke original slot -> Type
RejectedDiscovery (OrdinalOutside _) = Unit
RejectedDiscovery (NotRootAtOrdinal _ _) = Unit
RejectedDiscovery (PrefixTooShort _ _) = Unit
RejectedDiscovery (GuardRefused _ _ _ _) = Unit
RejectedDiscovery (CandidateTried _ _ _ _ (Left _)) = Unit
RejectedDiscovery (CandidateTried _ _ _ _ (Right _)) = Void
