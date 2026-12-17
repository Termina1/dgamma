module DGamma.L2R106SuccessFiveSite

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
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R105OriginalChildSite
import DGamma.L2R105TrialSuccess
import DGamma.L2R106FoundFive

%default total
%unbound_implicits off

||| Read the R105 original site from the retained genuine success witness.
||| No endpoint registry lookup is used to infer a historical birth.
export
0 successFiveSite : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {0 slot : Nat} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  (success : TrialSuccess ne ke tape slot) -> FoundFive tape (predecessorOrdinal (successfulCut success))
successFiveSite success = case originalChildSite (rootOccurrence (successfulBirth success))
  (observedCut (successfulCut success)) (actualRelocation success) (fst (fst (snd (retainedCertificate success)))) of
    (site ** exact) => MkFoundFive (ChildOf 2) (relocatedChild (actualRelocation success)) site exact
