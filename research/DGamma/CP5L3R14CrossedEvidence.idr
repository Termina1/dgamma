module DGamma.CP5L3R14CrossedEvidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14TapeEvidence
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

public export
0 l3r14CrossedEvidence : Bool -> List Type
l3r14CrossedEvidence side = l3r14TapeEvidence l3r14CrossedProtocol
  (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
