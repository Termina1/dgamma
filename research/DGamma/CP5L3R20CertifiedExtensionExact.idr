module DGamma.CP5L3R20CertifiedExtensionExact

import DGamma.CP3
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18CheckRawClaims
import DGamma.CP5L3R18ClaimCollision
import DGamma.CP5L3R18DistinctRawClaims
import DGamma.CP5L3R19CheckClosedClaims
import DGamma.CP5L3R19CheckPatchEdge
import DGamma.CP5L3R19ClaimLookup
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19ComposeRight
import DGamma.CP5L3R19EdgeClosure
import DGamma.CP5L3R19FindClaim
import DGamma.CP5L3R19PatchRejection
import DGamma.CP5L3R19RightPermutation
import DGamma.CP5L3R19SiblingPatchChecked
import DGamma.CP5L3R19SiblingPatchedMap
import DGamma.CP5L3R20CertifiedSiblingBatch
import DGamma.CP5L3R20CertifiedSiblingBatchExact
import DGamma.CP5L3R20ExtendCheckedBatch
import DGamma.CP5L3R20FixtureCandidate
import DGamma.CP5L3R20FixtureCertifiedHit
import DGamma.CP5L3R7SiblingRenamings
import Data.Either
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The certified selector's batch passes the independent finite checker
||| and returns the very R19 computed map consumed by Unit A.
public export
0 l3r20CertifiedExtensionExact :
  l3r20ExtendCheckedBatch (the (DecEq Nat) %search) (fst l3r7SiblingRenamings)
    isZero isZero l3r20CertifiedSiblingBatch = Right l3r19SiblingPatchedMap
l3r20CertifiedExtensionExact = observe l3r20CertifiedSiblingBatch l3r20CertifiedSiblingBatchExact
  where
    0 observe : (batch : List (Nat, Nat)) -> batch = [(1, 1), (2, 2)] ->
      l3r20ExtendCheckedBatch (the (DecEq Nat) %search) (fst l3r7SiblingRenamings)
        isZero isZero batch = Right l3r19SiblingPatchedMap
    observe _ Refl = Refl
