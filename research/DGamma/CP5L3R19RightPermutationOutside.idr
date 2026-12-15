module DGamma.CP5L3R19RightPermutationOutside

import DGamma.CP3
import DGamma.CP5L3R19ClaimImage
import DGamma.CP5L3R19ClaimLookup
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19EdgeClosure
import DGamma.CP5L3R19FindClaim
import DGamma.CP5L3R19RightPermutation
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Both directions fix every name outside the old images of the batch.
||| Closure is used for the backward direction, whose search uses targets.
public export
0 l3r19RightPermutationOutside : (natEq : DecEq Nat) -> (old : NameBijection Nat) ->
  {protectLeft, protectRight : Nat -> Bool} -> (batch : List (Nat, Nat)) ->
  (0 certified : L3R19ClosedClaims old protectLeft protectRight batch) -> (query : Nat) ->
  (0 outside : (edge : (Nat, Nat)) -> Elem edge batch -> Not (renameForward old (fst edge) = query)) ->
  ( renameForward (l3r19RightPermutation natEq old batch certified) query = query,
    renameBackward (l3r19RightPermutation natEq old batch certified) query = query )
l3r19RightPermutationOutside natEq old batch certified query outside =
  (fwd (l3r19FindClaim natEq (\pair => renameForward old (fst pair)) batch query),
   bwd (l3r19FindClaim natEq snd batch query))
  where
    0 fwd : (seen : L3R19ClaimLookup (\pair => renameForward old (fst pair)) batch query) ->
      l3r19ClaimImage snd query seen = query
    fwd (L3R19ClaimMiss _) = Refl
    fwd (L3R19ClaimHit edge at exact) = void (outside edge at exact)

    0 bwd : (seen : L3R19ClaimLookup snd batch query) ->
      l3r19ClaimImage (\pair => renameForward old (fst pair)) query seen = query
    bwd (L3R19ClaimMiss _) = Refl
    bwd (L3R19ClaimHit _ at exact) = case coveredNewImage (indexAll at (checkedEdges certified)) of
      (edge ** (included, oldImage)) => void (outside edge included (trans oldImage exact))
