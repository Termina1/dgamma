module DGamma.CP5L3R19CrossedCP3Premises

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureEndpoints
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedIndependent
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15CrossedDiscipline
import DGamma.CP5L3R19CP3Premises
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual R16 antecedents other than the independent input-history
||| choice. Both controls below use these same tapes and these proofs.
public export
0 l3r19CrossedCP3Premises :
  L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
    (DPair.fst (DPair.snd (l3r7FixtureReach False)))
    (DPair.fst (DPair.snd (l3r7FixtureReach True)))
l3r19CrossedCP3Premises =
  case l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r7FixtureReach False))) of
    (alignedL, totalL) => case l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r7FixtureReach True))) of
      (alignedR, totalR) => case l3r7FixtureEndpoints False of
        (_, quietL, cleanL, _, _, _, _, _) => case l3r7FixtureEndpoints True of
          (_, quietR, cleanR, _, _, _, _, _) => MkL3R19CP3Premises
            alignedL alignedR (l3r15CrossedDiscipline False) (l3r15CrossedDiscipline True)
            Refl Refl quietL quietR cleanL cleanR totalL totalR
            (l3r14CrossedIndependent False (the (DecEq Void) %search))
            (l3r14CrossedIndependent True (the (DecEq Void) %search))
