module DGamma.CP5L3R19SiblingPatchedIdentity

import DGamma.CP3
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R19ClaimImage
import DGamma.CP5L3R19ClaimLookup
import DGamma.CP5L3R19ComposeRight
import DGamma.CP5L3R19FindClaim
import DGamma.CP5L3R19RightPermutation
import DGamma.CP5L3R19SiblingPatchedMap
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The algorithmic output is pointwise identity in both directions on
||| the entire raw domain, not a record equality to the hand-picked map.
public export
0 l3r19SiblingPatchedIdentity : (actor : Nat) ->
  (renameForward l3r19SiblingPatchedMap actor = actor, renameBackward l3r19SiblingPatchedMap actor = actor)
l3r19SiblingPatchedIdentity Z = (Refl, Refl)
l3r19SiblingPatchedIdentity (S Z) = (Refl, Refl)
l3r19SiblingPatchedIdentity (S (S Z)) = (Refl, Refl)
l3r19SiblingPatchedIdentity (S (S (S rest))) = (Refl, Refl)
