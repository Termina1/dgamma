module DGamma.CP5L3R19SiblingPatchChecked

import DGamma.CP3
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R18CheckRawClaims
import DGamma.CP5L3R18ClaimCollision
import DGamma.CP5L3R18DistinctRawClaims
import DGamma.CP5L3R19CheckClosedClaims
import DGamma.CP5L3R19CheckPatchEdge
import DGamma.CP5L3R19ClaimLookup
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19EdgeClosure
import DGamma.CP5L3R19FindClaim
import DGamma.CP5L3R19PatchRejection
import Data.Either
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The batch read back by SelectedSiblingClaimsExact really passes the
||| checker; this is not a hand-constructed disjointness/closure witness.
public export
0 l3r19SiblingPatchChecked : L3R19ClosedClaims (fst l3r7SiblingRenamings) isZero isZero [(1, 1), (2, 2)]
l3r19SiblingPatchChecked = fromRight
  (l3r19CheckClosedClaims (the (DecEq Nat) %search) (fst l3r7SiblingRenamings) isZero isZero [(1, 1), (2, 2)])
  {isRight = ItIsRight}
