module DGamma.CP5L3R19RightPermutationAtClaim

import DGamma.CP3
import DGamma.CP5L3R19ClaimImage
import DGamma.CP5L3R19ClaimImageAt
import DGamma.CP5L3R19ClaimLookup
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19DistinctClaimKeys
import DGamma.CP5L3R19FindClaim
import DGamma.CP5L3R19RightPermutation
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| At each selected edge, the patch realizes its declared correspondence
||| in both directions. The original source is represented on the right
||| using its image under the input bijection.
public export
0 l3r19RightPermutationAtClaim : (natEq : DecEq Nat) -> (old : NameBijection Nat) ->
  {protectLeft, protectRight : Nat -> Bool} -> (batch : List (Nat, Nat)) ->
  (0 certified : L3R19ClosedClaims old protectLeft protectRight batch) ->
  (edge : (Nat, Nat)) -> Elem edge batch ->
  ( renameForward (l3r19RightPermutation natEq old batch certified) (renameForward old (fst edge)) = snd edge,
    renameBackward (l3r19RightPermutation natEq old batch certified) (snd edge) = renameForward old (fst edge) )
l3r19RightPermutationAtClaim natEq old batch certified edge position =
  ( l3r19ClaimImageAt snd (fst (l3r19DistinctClaimKeys old (noCollisions certified)))
      (l3r19FindClaim natEq (\pair => renameForward old (fst pair)) batch (renameForward old (fst edge))) edge position Refl,
    l3r19ClaimImageAt (\pair => renameForward old (fst pair)) (snd (l3r19DistinctClaimKeys old (noCollisions certified)))
      (l3r19FindClaim natEq snd batch (snd edge)) edge position Refl )
