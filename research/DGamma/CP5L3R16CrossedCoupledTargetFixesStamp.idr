module DGamma.CP5L3R16CrossedCoupledTargetFixesStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOneForcedMapping
import DGamma.CP5L3R11CrossedRegistrationLive
import DGamma.CP5L3R16CrossedTargetFixesOne
import DGamma.Metatheory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Keeping CP3 current-generation coupling while repairing the endpoint
||| requires fixing the full historical 1@2 stamp, not merely replacing a
||| presentation of the current bijection. No A9 premise is used here.
public export
0 l3r16CrossedCoupledTargetFixesStamp : (sideL, sideR : Bool) ->
  {historical, targetHistory : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (current : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) registered) ->
  (targetTree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) targetHistory
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) targetTree (currentNameBijection current) ->
  generationForward historical (MkRegistrationGeneration 1 2) = MkRegistrationGeneration 1 2
l3r16CrossedCoupledTargetFixesStamp sideL sideR registered current targetTree target =
  justInjective (trans (sym (fst (l3r11CrossedOneForcedMapping sideL sideR registered current)))
    (trans (cong (\actor => lookupCurrentGeneration @{the (DecEq Nat) %search} actor (rightFinalGenerations registered))
      (l3r16CrossedTargetFixesOne sideL sideR targetTree (currentNameBijection current) target))
      (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1)
        (snd (l3r11CrossedRegistrationLive sideL sideR registered)))))
