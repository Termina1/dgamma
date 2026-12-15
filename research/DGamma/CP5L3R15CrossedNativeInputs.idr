module DGamma.CP5L3R15CrossedNativeInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R14CrossedDisciplinePlacementObligation
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedReduction
import DGamma.CP5L3R15CrossedDiscipline
import DGamma.CP5L3R15CrossedReductionPlacement
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both R14 residuals are now supplied at the exact same producer-owned
||| indices: the completed native discipline and placement on its reduction.
public export
0 l3r15CrossedNativeInputs : L3R14CrossedDisciplinePlacementObligation
l3r15CrossedNativeInputs side = (l3r15CrossedDiscipline side **
  l3r15CrossedReductionPlacement side (l3r14CrossedReduction side (l3r15CrossedDiscipline side)))
