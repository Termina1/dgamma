module DGamma.CP5L3R14CrossedPremises

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureEndpoints
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13CrossedSupportMatchesActive
import DGamma.CP5L3R14CrossedIndependent
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14ReplayFromDiscipline
import DGamma.Metatheory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All original replay fields at the common protocol, conditional only on
||| the exact still-unsupplied native RegistrationDiscipline of this side.
public export
0 l3r14CrossedPremises : (side : Bool) ->
  RegistrationDiscipline l3r14CrossedProtocol (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side))) ->
  CanonicalizationPremises Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))
l3r14CrossedPremises side discipline =
  case l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r7FixtureReach side))) of
    (aligned, totality) => case l3r7FixtureEndpoints side of
      (_, isQuiet, noFailure, _, _, _, _, _) => MkCanonicalizationPremises
        (l3r14ReplayFromDiscipline l3r14CrossedProtocol (the (DecEq Nat) %search) (the (DecEq Void) %search)
          (DPair.fst (DPair.snd (l3r7FixtureReach side))) aligned discipline Refl Refl isQuiet noFailure
          totality (l3r14CrossedIndependent side (the (DecEq Void) %search)) (l3r13CrossedSupportMatchesActive side))
