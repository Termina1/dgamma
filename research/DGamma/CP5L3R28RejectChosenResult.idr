module DGamma.CP5L3R28RejectChosenResult

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R19ChosenConfluenceResult
import DGamma.CP5L3R28RejectEveryEndpoint
import DGamma.CP5L3R28RightReach
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| For a supplied SameInputs on these two actual tapes, negate its exact
||| R19 chosen result. This alone does not inhabit the R19 premises.
public export
0 l3r28RejectChosenResult :
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))) ->
  Not (L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) inputs)
l3r28RejectChosenResult inputs result = l3r28RejectEveryEndpoint (generatedRegistrationTree inputs)
  (chosen (chosenControl result)) (chosenEndpoint (chosenControl result))
