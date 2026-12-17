module DGamma.CP5L3R16CrossedNameOneFromHistory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOneForcedMapping
import DGamma.CP5L3R11CrossedRegistrationLive
import DGamma.CP5L3R16RosterLookupName
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| At the childful original row, CP3 couples the raw name to the historical
||| image for any supplied maps and any valid tree on these tapes.
public export
0 l3r16CrossedNameOneFromHistory : (sideL, sideR : Bool) ->
  {historical : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (current : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) registered) ->
  renameForward (currentNameBijection current) 1 = generationName (generationForward historical (MkRegistrationGeneration 1 2))
l3r16CrossedNameOneFromHistory sideL sideR {historical} registered current =
  l3r16RosterLookupName (renameForward (currentNameBijection current) 1)
    (generationForward historical (MkRegistrationGeneration 1 2))
    (trans (sym (cong (lookupCurrentGeneration @{the (DecEq Nat) %search}
      (renameForward (currentNameBijection current) 1)) (snd (l3r11CrossedRegistrationLive sideL sideR registered))))
      (fst (l3r11CrossedOneForcedMapping sideL sideR registered current)))
