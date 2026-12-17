module DGamma.CP5L3R18CheckRawClaims

import DGamma.CP5L3R18ClaimCollision
import DGamma.CP5L3R18DistinctRawClaims
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Validate the combined finite claims, even if each separate query had
||| exactly one candidate. Do not silently drop repeated raw endpoints.
public export
l3r18CheckRawClaims : DecEq Nat -> (claims : List (Nat, Nat)) ->
  Either L3R18ClaimCollision (L3R18DistinctRawClaims claims)
l3r18CheckRawClaims _ [] = Right L3R18NoClaims
l3r18CheckRawClaims natEq ((left, right) :: remaining) = case isElem @{natEq} left (map fst remaining) of
  Yes _ => Left (L3R18RepeatedSource left)
  No freshSource => case isElem @{natEq} right (map snd remaining) of
    Yes _ => Left (L3R18RepeatedTarget right)
    No freshTarget => case l3r18CheckRawClaims natEq remaining of
      Left collision => Left collision
      Right certified => Right (L3R18AddClaim freshSource freshTarget certified)
