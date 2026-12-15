module DGamma.CP5L3R35RejectFixedObligation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R19FixedConfluenceObligation
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import DGamma.CP5L3R34FixedCandidateConditional
import DGamma.CP5L3R35ForkAdmission
import Decidable.Equality

%default total
%unbound_implicits off

||| Refutes the R19 research fixed-map birth-evidence candidate at its
||| exact host. No A9 matching is assumed or inferred by this application.
public export
0 l3r35RejectFixedObligation : Not L3R19FixedConfluenceObligation
l3r35RejectFixedObligation = l3r34FixedCandidateConditional l3r35ForkAdmission
