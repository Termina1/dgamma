module DGamma.CP5L3R21SelectResident

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R18ResolveAncestry
import DGamma.CP5L3R18SelectBirthInPool
import DGamma.CP5L3R20ActivationLedgers
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20BirthEligibility
import DGamma.CP5L3R20SelectFromPairs
import DGamma.CP5L3R21ResidentCandidate
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedEligibility
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Run the original solver on the generated ledger from the checked
||| activation pair; raw images and endpoint maps are not selector inputs.
public export
0 l3r21SelectResident : Either L3R18AnchorFailure
  (L3R18PoolMatch (L3R18BirthCandidate l3r14CrossedProtocol (l3r21RetainedCursor True)))
l3r21SelectResident = l3r20SelectFromPairs
  (the (DecEq Nat) %search) (the (DecEq (Nat, Nat, List (Nat, Nat, Nat))) %search)
  [DPair.fst l3r21RetainedEligibility] (l3r21ResidentCandidate False) [l3r21ResidentCandidate True]
