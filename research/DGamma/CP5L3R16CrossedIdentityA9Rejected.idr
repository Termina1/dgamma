module DGamma.CP5L3R16CrossedIdentityA9Rejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16CrossedActualA9ForcesStamp
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The identity historical map passes CP3 input but not the separate A9
||| guard: the authentic sibling retirements have opposite order.
public export
0 l3r16CrossedIdentityA9Rejected :
  {mapping : RegistrationGenerationBijection Nat} ->
  mapping = identityRegistrationGenerationBijection ->
  Not (GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) mapping)
l3r16CrossedIdentityA9Rejected Refl paired =
  case l3r16CrossedActualA9ForcesStamp identityRegistrationGenerationBijection paired of Refl impossible
