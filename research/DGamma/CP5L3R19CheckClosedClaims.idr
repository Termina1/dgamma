module DGamma.CP5L3R19CheckClosedClaims

import DGamma.CP3
import DGamma.CP5L3R18CheckRawClaims
import DGamma.CP5L3R18ClaimCollision
import DGamma.CP5L3R18DistinctRawClaims
import DGamma.CP5L3R19CheckPatchEdge
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19EdgeClosure
import DGamma.CP5L3R19PatchRejection
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Certify only the exact proposed batch. Reject collisions even if the
||| offending lines would otherwise have identical coverage.
public export
l3r19CheckClosedClaims : DecEq Nat -> (old : NameBijection Nat) -> (protectLeft, protectRight : Nat -> Bool) ->
  (batch : List (Nat, Nat)) -> Either L3R19PatchRejection (L3R19ClosedClaims old protectLeft protectRight batch)
l3r19CheckClosedClaims natEq old protectLeft protectRight batch = case l3r18CheckRawClaims natEq batch of
  Left conflict => Left (L3R19ConflictingClaims conflict)
  Right distinct => case checkEvery batch of
    Left rejected => Left rejected
    Right allEdges => Right (MkL3R19ClosedClaims distinct allEdges)
  where
    checkEvery : (pending : List (Nat, Nat)) ->
      Either L3R19PatchRejection (All (L3R19EdgeClosure old protectLeft protectRight batch) pending)
    checkEvery [] = Right []
    checkEvery (edge :: rest) = case l3r19CheckPatchEdge natEq old protectLeft protectRight batch edge of
      Left rejected => Left rejected
      Right checked => case checkEvery rest of
        Left rejected => Left rejected
        Right later => Right (checked :: later)
