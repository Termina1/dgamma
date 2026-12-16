module DGamma.CP5L3R14CrossedCapitalsGivenNativeInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13CrossedCanonicalCapitalObligation
import DGamma.CP5L3R14CrossedCapitalFromPlacement
import DGamma.CP5L3R14CrossedDisciplinePlacementObligation
import DGamma.CP5L3R14CrossedPremises
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedReduction
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Complete the R13 capital pair from the two exact original disciplines
||| and the placements on their respective producer-owned reductions. No
||| replay, deletion, sorting or accounting capital is supplied by the caller.
public export
0 l3r14CrossedCapitalsGivenNativeInputs : L3R14CrossedDisciplinePlacementObligation ->
  L3R13CrossedCanonicalCapitalObligation
l3r14CrossedCapitalsGivenNativeInputs input = (l3r14CrossedProtocol ** (build False, build True))
  where
    0 build : (side : Bool) -> IndependentCanonicalSchedule Nat Void Unit Void (const Unit) l3r14CrossedProtocol
      (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
    build side = case input side of
      (discipline ** placed) => l3r14CrossedCapitalFromPlacement side (l3r14CrossedPremises side discipline)
        (l3r14CrossedReduction side discipline) placed
