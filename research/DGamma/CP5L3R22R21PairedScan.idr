module DGamma.CP5L3R22R21PairedScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RegistrationTree
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the original R21 CP3 scanner, not a second hand-built matching
||| certificate. Both projected domains are native to this one acceptance.
public export
0 l3r22R21PairedScan :
  L3R22PairedNativeScan (the (DecEq Nat) %search) (snd l3r21FixedMaps)
    Z emptyRegistrationIndex (DPair.fst (DPair.snd (l3r21RetainedReach False))) (leftFinalIndex l3r21RegistrationTree)
    Z emptyRegistrationIndex (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightFinalIndex l3r21RegistrationTree) [] []
l3r22R21PairedScan = l3r22ProjectPairedScan (generationTraceCorrespondence l3r21RegistrationTree)
