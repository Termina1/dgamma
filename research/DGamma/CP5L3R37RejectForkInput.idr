module DGamma.CP5L3R37RejectForkInput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R37RejectForkControls
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The exact shared-prefix fork input of both R33 and R35, not a new
||| execution. Its unmatched real retirement refutes the reduced conjunct.
public export
0 l3r37RejectForkInput : Not (L3R37ProposedInput (DPair.fst l3r33SameInputs))
l3r37RejectForkInput proposed = l3r37RejectForkControls
  (generatedGenerationBijection (DPair.fst l3r33SameInputs)) (stampedControls proposed)
