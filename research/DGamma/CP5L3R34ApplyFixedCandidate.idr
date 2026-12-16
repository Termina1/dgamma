module DGamma.CP5L3R34ApplyFixedCandidate

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19FixedConfluenceObligation
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33ActualPremises
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Apply exact R19 Fixed at the original R33 CP3 input, conditional on its
||| still-unproved full R18 admission. The fourteen CP3 premises are supplied.
public export
0 l3r34ApplyFixedCandidate : L3R19FixedConfluenceObligation ->
  (0 births : L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst l3r33SameInputs)) ->
  ConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork)
    (generatedGenerationBijection (DPair.fst l3r33SameInputs))
    (currentNameBijection (endpointRenaming (DPair.fst l3r33SameInputs)))
l3r34ApplyFixedCandidate candidate births = candidate
  (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
  (MkSystemState () emptyContext) (DPair.fst (l3r21RetainedReach True)) (afterRetire l3r33ActualFork)
  (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork)
  l3r33ActualPremises (DPair.fst l3r33SameInputs) births
