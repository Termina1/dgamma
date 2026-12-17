module DGamma.CP5L3R31FixedBirthAtR21

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R31BackwardBirthDemand
import DGamma.CP5L3R31ForwardBirthDemand
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine R18 fixed-birth evidence on the original nonidentity R21 input,
||| not on a substituted identity map or an endpoint-equivalent execution.
||| No A9, endpoint equivalence or schedule is needed by this producer.
public export
0 l3r31FixedBirthAtR21 :
  L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst l3r21SameInputs)
l3r31FixedBirthAtR21 = MkL3R18FixedBirthEvidence
  (l3r21RetainedWord False) (l3r21RetainedWord True)
  (l3r21RetainedCursor False) (l3r21RetainedCursor True) Refl Refl
  l3r31ForwardBirthDemand l3r31BackwardBirthDemand
