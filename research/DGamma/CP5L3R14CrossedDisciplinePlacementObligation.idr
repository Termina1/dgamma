module DGamma.CP5L3R14CrossedDisciplinePlacementObligation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedReduction
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| OPEN. The exact two remaining inputs per original side: actual CP3
||| discipline, and the placement of its own O10/O11-produced reduction.
||| No inhabitant is provided and neither earlier obligation is changed.
public export
0 L3R14CrossedDisciplinePlacementObligation : Type
L3R14CrossedDisciplinePlacementObligation = (side : Bool) ->
  (discipline : RegistrationDiscipline l3r14CrossedProtocol (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
    CanonicalInputPlacement Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (reducedFinal (l3r14CrossedReduction side discipline)) []
      (reducedTrace (l3r14CrossedReduction side discipline)) (reducedTrace (l3r14CrossedReduction side discipline)))
