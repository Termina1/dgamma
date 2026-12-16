module DGamma.CP5L3R19PatchRejectionsChecked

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
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Negative evaluations of the actual checker, not malformed proofs.
||| The one-sided protection example isolates the old-right-image guard
||| instead of letting the earlier source guard mask it.
public export
0 l3r19PatchRejectionsChecked :
  ( l3r19CheckClosedClaims (the (DecEq Nat) %search) (fst l3r7SiblingRenamings) isZero isZero [(1, 1)] =
      Left (L3R19UncoveredOldImage 2),
    l3r19CheckClosedClaims (the (DecEq Nat) %search) (fst l3r7SiblingRenamings) isZero isZero [(1, 3), (2, 2)] =
      Left (L3R19EscapingTarget 3),
    l3r19CheckClosedClaims (the (DecEq Nat) %search) (fst l3r7SiblingRenamings) isZero isZero [(0, 0)] =
      Left (L3R19ProtectedSource 0),
    l3r19CheckClosedClaims (the (DecEq Nat) %search) (fst l3r7SiblingRenamings) (const False) isZero [(0, 1)] =
      Left (L3R19ProtectedOldImage 0),
    l3r19CheckClosedClaims (the (DecEq Nat) %search) (fst l3r7SiblingRenamings) isZero isZero [(1, 0)] =
      Left (L3R19ProtectedTarget 0),
    l3r19CheckClosedClaims (the (DecEq Nat) %search) (fst l3r7SiblingRenamings) isZero isZero [(1, 1), (1, 2)] =
      Left (L3R19ConflictingClaims (L3R18RepeatedSource 1)),
    l3r19CheckClosedClaims (the (DecEq Nat) %search) (fst l3r7SiblingRenamings) isZero isZero [(1, 1), (2, 1)] =
      Left (L3R19ConflictingClaims (L3R18RepeatedTarget 1)) )
l3r19PatchRejectionsChecked = (Refl, Refl, Refl, Refl, Refl, Refl, Refl)
