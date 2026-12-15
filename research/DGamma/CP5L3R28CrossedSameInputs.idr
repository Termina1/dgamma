module DGamma.CP5L3R28CrossedSameInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CoupleExternalBirths
import DGamma.CP5L3R12CrossedExternalWord
import DGamma.CP5L3R12CrossedRootStamp
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12PairExternalWords
import DGamma.CP5L3R28CrossedCurrent
import DGamma.CP5L3R28CrossedRegistration
import DGamma.CP5L3R28RightExternalWord
import DGamma.CP5L3R28RightReach
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine exact CP3 input witness, with the old crossed maps and the
||| new native registration and external observations on the right.
public export
0 l3r28CrossedSameInputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
  (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))
l3r28CrossedSameInputs = MkSameOrchestrationModuloGenerated (snd l3r7SiblingRenamings)
  (l3r12PairExternalWords (l3r12CrossedExternalWord False) l3r28RightExternalWord)
  (l3r12CoupleExternalBirths {mapping = snd l3r7SiblingRenamings}
    (l3r12CrossedExternalWord False) l3r28RightExternalWord l3r12CrossedRootStamp)
  l3r28CrossedRegistration l3r28CrossedCurrent
