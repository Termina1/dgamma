module DGamma.L2R102RunCertifiedRelocation

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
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
import DGamma.L2R101CertifyLiteralRelocation
import DGamma.L2R101CursorControls
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R102RunObservedRelocation

%default total
%unbound_implicits off

||| Certify the tape actually returned by the observed runner. Original
||| forcing and phase acceptance are premises; rank, exact drop-five and
||| reached scanner acceptance are conclusions on that tape, not ATTACH.
export
runCertifiedRelocation : (0 ne : DecEq Nat) -> (0 ke : DecEq Bool) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (0 original : Transitions a z) ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) original) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) original) ->
  (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain original) (locatedActionOrdinal birth)) ->
  (0 accepted : phaseScanOk ne ke (nativeTrailOfChain original) = True) ->
  Either (Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut)) (OriginalSuffixRefusal (afterActionOccurrence birth)))
    (Subset (RelocatedTape birth cut) (\run =>
      (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst (packetEdgeDictionaries (locatedTransition birth)))
        (snd (packetEdgeDictionaries (locatedTransition birth))) comp ordinal prior = True,
        (nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) (relocatedChild run), OInsertTag) :: cursorControls (Just OwnerBegin),
          EmptyChildPayload (relocatedChild run), OriginalSuffixGrammar (afterActionOccurrence birth)),
        LiteralRankedRelocation ne ke original birth ordinal cut run)))
runCertifiedRelocation ne ke original birth cut prior {initialName} {initialKey} initialValid unique forced accepted =
  case runObservedRelocation birth cut prior {initialName} {initialKey} initialValid unique of
    Left refusal => Left refusal
    Right (Element run evidence) => Right (Element run
      (fst evidence, snd evidence,
        certifyLiteralRelocation ne ke original birth cut run (fst (snd evidence))
          (fst (snd (snd evidence))) (snd (snd (snd evidence))) forced accepted))
