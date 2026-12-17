module DGamma.CP5L3R19RightPermutation

import DGamma.CP3
import DGamma.CP5L3R18DistinctRawClaims
import DGamma.CP5L3R19ClaimImage
import DGamma.CP5L3R19ClaimLookup
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19DistinctClaimKeys
import DGamma.CP5L3R19EdgeClosure
import DGamma.CP5L3R19FindClaim
import DGamma.CP5L3R19PatchRoundTrip
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| The right-side permutation sends old(left) to newRight on the batch
||| and is identity elsewhere. Both runtime directions are finite searches;
||| neither direction runs the erased proof or consults an endpoint.
public export
l3r19RightPermutation : DecEq Nat -> (old : NameBijection Nat) -> {protectLeft, protectRight : Nat -> Bool} ->
  (batch : List (Nat, Nat)) -> (0 certified : L3R19ClosedClaims old protectLeft protectRight batch) -> NameBijection Nat
l3r19RightPermutation natEq old batch certified = MkNameBijection
  (\n => l3r19ClaimImage snd n (l3r19FindClaim natEq (\pair => renameForward old (fst pair)) batch n))
  (\n => l3r19ClaimImage (\pair => renameForward old (fst pair)) n (l3r19FindClaim natEq snd batch n))
  (l3r19PatchRoundTrip natEq batch (\pair => renameForward old (fst pair)) snd
    (snd (l3r19DistinctClaimKeys old (noCollisions certified)))
    (\_, at => coveredNewImage (indexAll at (checkedEdges certified))))
  (l3r19PatchRoundTrip natEq batch snd (\pair => renameForward old (fst pair))
    (fst (l3r19DistinctClaimKeys old (noCollisions certified)))
    (\_, at => coveredOldImage (indexAll at (checkedEdges certified))))
