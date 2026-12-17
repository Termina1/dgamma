module DGamma.CP5L3R13CrossedReductionSupport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R13CrossedSupportMatchesActive
import DGamma.CP5L3R13EndpointActiveSame
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use a supplied reduction's own endpoint relation and reduced bundle.
||| The original Lemma-70 field is already proved independently.
public export
0 l3r13CrossedReductionSupport : (side : Bool) ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (reduction : ClosingFreeReduction Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  (actor : Nat) ->
  isSupported @{the (DecEq Nat) %search} @{the (DecEq Void) %search} actor (DPair.fst (l3r7FixtureReach side)) =
  isSupported @{the (DecEq Nat) %search} @{the (DecEq Void) %search} actor (reducedFinal reduction)
l3r13CrossedReductionSupport side protocol reduction actor =
  trans (l3r13CrossedSupportMatchesActive side actor)
    (trans (l3r13EndpointActiveSame (the (DecEq Nat) %search) (the (DecEq Void) %search) (cumulativeEndpoint reduction) actor)
      (sym (replaySupportMatchesActive (chainReplayCapital (reducedPremises reduction)) actor)))
