module DGamma.CP5L3R29RejectChosenObligation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19ChosenConfluenceObligation
import DGamma.CP5L3R19ChosenConfluenceResult
import DGamma.CP5L3R28CrossedSameInputs
import DGamma.CP5L3R28RejectChosenResult
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R29AsymmetricPremises
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Refute precisely the CP3-only R19 chosen-map research prototype at
||| its fixed host, not the separate fixed-map prototype or O21/A9.
public export
0 l3r29RejectChosenObligation : Not L3R19ChosenConfluenceObligation
l3r29RejectChosenObligation proposed = l3r28RejectChosenResult l3r28CrossedSameInputs
  (proposed (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
    (MkSystemState () emptyContext) (DPair.fst (l3r7FixtureReach False)) (DPair.fst l3r28RightReach)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))
    l3r29AsymmetricPremises l3r28CrossedSameInputs)
