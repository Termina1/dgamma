module DGamma.CP5L3R37RejectCrossedInput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R32RejectR16CrossedBirthLengths
import DGamma.CP5L3R37LengthsFromBirths
import DGamma.CP5L3R37ProposedInput
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exact input used by the R16 refutation. Its crossed birth payloads
||| disagree already in width, independently of any control matching.
public export
0 l3r37RejectCrossedInput : Not (L3R37ProposedInput (DPair.fst (l3r12CrossedSameInputs False True)))
l3r37RejectCrossedInput proposed = l3r32RejectR16CrossedBirthLengths
  (l3r37LengthsFromBirths (exactBirths proposed))
