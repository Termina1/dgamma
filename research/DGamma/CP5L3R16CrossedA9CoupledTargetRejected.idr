module DGamma.CP5L3R16CrossedA9CoupledTargetRejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOneTwoRowRejected
import DGamma.CP5L3R16CrossedActualA9ForcesStamp
import DGamma.CP5L3R16CrossedNameOneFromHistory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the crossed originals, no choice of maps meets A9, CP3 current-map
||| coupling, AND exact endpoint equivalence simultaneously. The conclusion
||| alone does admit identity; this statement keeps the two extra guards.
public export
0 l3r16CrossedA9CoupledTargetRejected :
  {historical, targetHistory : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))) ->
  (current : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) registered) ->
  GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) historical ->
  (targetTree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) targetHistory
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))) ->
  Not (SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) targetTree (currentNameBijection current))
l3r16CrossedA9CoupledTargetRejected {historical} registered current paired targetTree target =
  l3r11CrossedOneTwoRowRejected False True targetTree (currentNameBijection current)
    (trans (l3r16CrossedNameOneFromHistory False True registered current)
      (cong generationName (l3r16CrossedActualA9ForcesStamp historical paired))) (controlsModuloVestigial target 1)
