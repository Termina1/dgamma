module DGamma.CP5L3R37CrossedA9NotEnough

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R13CrossedAcceptedA9
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R37RejectCrossedInput
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Conversely at the R16 crossed input the original A9 holds but exact
||| births at the SUPPLIED raw map fail. This is not about a chosen raw map.
public export
0 l3r37CrossedA9NotEnough :
  (GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))),
   Not (L3R37ProposedInput (DPair.fst (l3r12CrossedSameInputs False True))))
l3r37CrossedA9NotEnough = (l3r13CrossedAcceptedA9, l3r37RejectCrossedInput)
