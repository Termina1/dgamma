module DGamma.CP5L3R18RawClaimChecks

import DGamma.CP5L3R18CheckRawClaims
import DGamma.CP5L3R18ClaimCollision
import DGamma.CP5L3R18DistinctRawClaims
import Data.Either
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The raw images of the separate checked Child1 and Child3 selections
||| can coexist. Reusing the same source or target in a proposed finite
||| claim set fails, even though no single query computes such a conflict.
public export
0 l3r18RawClaimChecks :
  ( isRight (l3r18CheckRawClaims (the (DecEq Nat) %search) [(1, 1), (3, 3)]) = True,
    l3r18CheckRawClaims (the (DecEq Nat) %search) [(1, 1), (1, 3)] = Left (L3R18RepeatedSource 1),
    l3r18CheckRawClaims (the (DecEq Nat) %search) [(1, 1), (3, 1)] = Left (L3R18RepeatedTarget 1) )
l3r18RawClaimChecks = (Refl, Refl, Refl)
