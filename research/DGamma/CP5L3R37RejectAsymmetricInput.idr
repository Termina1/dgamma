module DGamma.CP5L3R37RejectAsymmetricInput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R32RejectAllR29BirthLengths
import DGamma.CP5L3R37LengthsFromBirths
import DGamma.CP5L3R37ProposedInput
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exclude every admitted CP3 input at the R29 fixture dictionaries,
||| using the actual Insert payloads. Control absence gives a separate reason.
public export
0 l3r37RejectAsymmetricInput :
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))) ->
  Not (L3R37ProposedInput inputs)
l3r37RejectAsymmetricInput inputs proposed = l3r32RejectAllR29BirthLengths inputs
  (l3r37LengthsFromBirths (exactBirths proposed))
