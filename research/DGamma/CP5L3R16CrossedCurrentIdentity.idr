module DGamma.CP5L3R16CrossedCurrentIdentity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedRegistrationLive
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The identity current map is compatible with the identity historical
||| map: the actual complete live rosters of any such tree coincide.
public export
0 l3r16CrossedCurrentIdentity : (sideL, sideR : Bool) ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search)
    identityRegistrationGenerationBijection (DPair.fst (DPair.snd (l3r7FixtureReach sideL)))
    (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (current : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search)
    identityRegistrationGenerationBijection (DPair.fst (DPair.snd (l3r7FixtureReach sideL)))
    (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) registered **
    currentNameBijection current = identityNameBijection)
l3r16CrossedCurrentIdentity sideL sideR registered =
  case l3r11CrossedRegistrationLive sideL sideR registered of
    (liveL, liveR) =>
      (MkCurrentEndpointRenaming identityNameBijection
        (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
        (\actor, stamp, found => Right (stamp ** (Refl,
          trans (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} actor) (trans liveR (sym liveL))) found)))
        (\actor, stamp, found => Right (stamp ** (Refl,
          trans (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} actor) (trans liveL (sym liveR))) found))) ** Refl)
