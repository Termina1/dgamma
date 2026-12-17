module DGamma.CP5L3R16CrossedEndpointIdentity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16CrossedOrdinaryIdentity
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exact CP3 endpoint equivalence for an alternative name map, even at any
||| supplied registration tree. This target does not assert current-map
||| compatibility with that tree's historical map.
public export
0 l3r16CrossedEndpointIdentity : (sideL, sideR : Bool) ->
  {historical : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) historical
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) registered identityNameBijection
l3r16CrossedEndpointIdentity sideL sideR registered =
  case l3r16CrossedOrdinaryIdentity sideL sideR of
    MkSystemEquivalentByRenaming ambient tables controls =>
      MkSystemEquivalentByRenamingModuloVestigial ambient tables
        (\actor => MkEndpointFiberRelatedModuloVestigial (Left (controls actor)))
