module DGamma.CP5L3R16CrossedMixedMapsRejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R16CrossedNameOneFromHistory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Keeping the original sibling historical map while switching only the
||| raw map to identity cannot satisfy CP3's CurrentEndpointRenaming.
public export
0 l3r16CrossedMixedMapsRejected : (sideL, sideR : Bool) ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) (snd l3r7SiblingRenamings)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (current : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search) (snd l3r7SiblingRenamings)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) registered) ->
  Not (currentNameBijection current = identityNameBijection)
l3r16CrossedMixedMapsRejected sideL sideR registered current fixed =
  case trans (sym (cong (\mapping => renameForward mapping 1) fixed))
    (l3r16CrossedNameOneFromHistory sideL sideR registered current) of
    Refl impossible
