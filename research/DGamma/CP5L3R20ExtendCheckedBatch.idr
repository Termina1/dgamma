module DGamma.CP5L3R20ExtendCheckedBatch

import DGamma.CP3
import DGamma.CP5L3R19CheckClosedClaims
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19ComposeRight
import DGamma.CP5L3R19PatchRejection
import DGamma.CP5L3R19RightPermutation
import Decidable.Equality

%default total
%unbound_implicits off

||| All-name extension is a separate finite check after selection and
||| eligibility. It consults no endpoints or historical maps.
public export
l3r20ExtendCheckedBatch : DecEq Nat -> NameBijection Nat -> (Nat -> Bool) -> (Nat -> Bool) ->
  List (Nat, Nat) -> Either L3R19PatchRejection (NameBijection Nat)
l3r20ExtendCheckedBatch natEq old protectL protectR batch =
  case l3r19CheckClosedClaims natEq old protectL protectR batch of
    Left rejected => Left rejected
    Right accepted => Right (l3r19ComposeRight old (l3r19RightPermutation natEq old batch accepted))
