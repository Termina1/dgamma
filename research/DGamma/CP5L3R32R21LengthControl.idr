module DGamma.CP5L3R32R21LengthControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R31FixedBirthAtR21
import DGamma.CP5L3R32FixedBirthLengths
import DGamma.CP5L3R32LengthFromR18
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine bilateral length admission on the two original R21 tapes and
||| their supplied nonidentity CP3 input. No ConfluenceResult is claimed.
public export
0 l3r32R21LengthControl : L3R32FixedBirthLengths (DPair.fst l3r21SameInputs)
l3r32R21LengthControl = l3r32LengthFromR18 l3r31FixedBirthAtR21
