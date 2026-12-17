module DGamma.CP5L3R19FixedSwappedExcluded

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18CrossedFixedBirthRejected
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19CrossedCP3Premises
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the original swapped-history input all old CP3 premises still hold.
||| It is exactly the newly added bilateral birth premise that fails.
public export
0 l3r19FixedSwappedExcluded :
  ( L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
      (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))),
    Not (L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst (l3r12CrossedSameInputs False True))) )
l3r19FixedSwappedExcluded = (l3r19CrossedCP3Premises, l3r18CrossedFixedBirthRejected l3r14CrossedProtocol)
