module DGamma.CP5L3R29AsymmetricPremises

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
import DGamma.CP5L3R28RightCapital
import DGamma.CP5L3R28RightHealth
import DGamma.CP5L3R28RightIndependent
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R29RightDiscipline
import DGamma.Metatheory
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All fourteen R19 CP3 antecedents at the actual asymmetric pair. The
||| separately supplied CP3 SameInputs is the R28 witness on these tapes.
public export
0 l3r29AsymmetricPremises :
  L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
    (DPair.fst (DPair.snd (l3r7FixtureReach False)))
    (DPair.fst (DPair.snd l3r28RightReach))
l3r29AsymmetricPremises =
  case l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r7FixtureReach False))) of
    (alignedL, totalL) => case l3r28RightCapital of
      (alignedR, totalR) => case l3r7FixtureEndpoints False of
        (_, quietL, cleanL, _, _, _, _, _) => case l3r28RightHealth of
          (_, quietR, cleanR) => MkL3R19CP3Premises
            alignedL alignedR (l3r15CrossedDiscipline False) l3r29RightDiscipline
            Refl Refl quietL quietR cleanL cleanR totalL totalR
            (l3r14CrossedIndependent False (the (DecEq Void) %search))
            (l3r28RightIndependent (the (DecEq Void) %search))
