module DGamma.L2R107LiteralSuccessInjective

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
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103OriginalGuardsPassed
import DGamma.L2R103CandidateExecution
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| Read back the successful constructor, including its own guard and
||| certificate. This is congruence on a result, not irrelevance of the
||| proof fields and not extensionality of anything in a runtime trail.
export
0 literalSuccessInjective : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 ordinal : Nat} ->
  (0 tape : Transitions a z) -> (0 left, right : TrialSuccess ne ke tape ordinal) ->
  (0 same : successAsResult tape left = successAsResult tape right) -> left = right
literalSuccessInjective tape (MkTrialSuccess lh lf lp lr lc) (MkTrialSuccess rh rf rp rr rc) same =
  inject (cong readSuccess same)
  where
    0 readSuccess : PhysicalDiscoveryResult ne ke tape ordinal -> Maybe (TrialSuccess ne ke tape ordinal)
    readSuccess (CandidateTried _ hit five passed (Right (Element run certificate))) =
      Just (MkTrialSuccess hit five passed run certificate)
    readSuccess _ = Nothing

    0 inject : {0 t : Type} -> {0 x, y : t} -> (0 exact : Just x = Just y) -> x = y
    inject Refl = Refl
