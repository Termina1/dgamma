module DGamma.CP5L3R37RetainedInputAdmitted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R21A9AtInputs
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R31FixedBirthAtR21
import DGamma.CP5L3R37BirthsFromR18
import DGamma.CP5L3R37ForgetA9
import DGamma.CP5L3R37ProposedInput
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine moved-activation 1@3 to 2@5 admits both new conjuncts. The
||| control domains are empty here; this is not a retirement application.
public export
0 l3r37RetainedInputAdmitted : L3R37ProposedInput (DPair.fst l3r21SameInputs)
l3r37RetainedInputAdmitted = MkL3R37ProposedInput
  (l3r37BirthsFromR18 l3r31FixedBirthAtR21) (l3r37ForgetA9 l3r21A9AtInputs)
