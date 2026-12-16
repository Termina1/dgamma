module DGamma.L2R105TrialSuccess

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
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103OriginalGuardsPassed

%default total
%unbound_implicits off

||| Stored successful arm of R103, including the complete erased R102
||| evidence, not just a success bit or a replacement certificate.
public export
record TrialSuccess {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String}
    (ne : DecEq Nat) (ke : DecEq Bool) (0 original : Transitions a z) (0 slot : Nat) where
  constructor MkTrialSuccess
  successfulBirth : RootBirthAt original slot
  successfulCut : FiveBeforeBirth successfulBirth
  0 passedGuards : OriginalGuardsPassed ne ke original (locatedActionOrdinal (rootOccurrence successfulBirth))
  actualRelocation : RelocatedTape (rootOccurrence successfulBirth) (observedCut successfulCut)
  0 retainedCertificate :
    (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
      (fst (packetEdgeDictionaries (locatedTransition (rootOccurrence successfulBirth))))
      (snd (packetEdgeDictionaries (locatedTransition (rootOccurrence successfulBirth))))
      (birthComponent successfulBirth) (predecessorOrdinal successfulCut) (preBirthTrail successfulBirth) = True,
      (nativeRequests (cutSuffix (observedCut successfulCut)) =
        (OInsert 5 (ChildOf 2) (relocatedChild actualRelocation), OInsertTag) :: cursorControls (Just OwnerBegin),
        EmptyChildPayload (relocatedChild actualRelocation), OriginalSuffixGrammar (afterActionOccurrence (rootOccurrence successfulBirth))),
      LiteralRankedRelocation ne ke original (rootOccurrence successfulBirth) (predecessorOrdinal successfulCut)
        (observedCut successfulCut) actualRelocation)
