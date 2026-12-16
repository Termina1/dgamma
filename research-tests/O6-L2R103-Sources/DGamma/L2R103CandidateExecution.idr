module DGamma.L2R103CandidateExecution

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

%default total
%unbound_implicits off

||| Literal R102 result specialized to the observed birth and cut. Keep
||| both refusal types and the certificate indexed to the exact returned tape.
public export
CandidateExecution : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {original : Transitions a z} -> {slot : Nat} ->
  (hit : RootBirthAt original slot) -> FiveBeforeBirth hit -> Type
CandidateExecution ne ke {original} hit five =
  Either (Either (PacketSpineFailure (Just ChildBirth) (cutSuffix (observedCut five)))
      (OriginalSuffixRefusal (afterActionOccurrence (rootOccurrence hit))))
    (Subset (RelocatedTape (rootOccurrence hit) (observedCut five)) (\reached =>
      (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
        (fst (packetEdgeDictionaries (locatedTransition (rootOccurrence hit))))
        (snd (packetEdgeDictionaries (locatedTransition (rootOccurrence hit))))
        (birthComponent hit) (predecessorOrdinal five) (preBirthTrail hit) = True,
        (nativeRequests (cutSuffix (observedCut five)) =
          (OInsert 5 (ChildOf 2) (relocatedChild reached), OInsertTag) :: cursorControls (Just OwnerBegin),
          EmptyChildPayload (relocatedChild reached), OriginalSuffixGrammar (afterActionOccurrence (rootOccurrence hit))),
        LiteralRankedRelocation ne ke original (rootOccurrence hit) (predecessorOrdinal five) (observedCut five) reached)))
