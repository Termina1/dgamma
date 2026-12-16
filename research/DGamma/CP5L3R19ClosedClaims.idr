module DGamma.CP5L3R19ClosedClaims

import DGamma.CP3
import DGamma.CP5L3R18DistinctRawClaims
import DGamma.CP5L3R19EdgeClosure
import Data.List.Quantifiers

%default total
%unbound_implicits off

||| Explicit admissibility certificate for a particular finite batch. No
||| assertion says an arbitrary collection can be completed into one.
public export
record L3R19ClosedClaims (old : NameBijection Nat) (protectLeft, protectRight : Nat -> Bool)
  (batch : List (Nat, Nat)) where
  constructor MkL3R19ClosedClaims
  0 noCollisions : L3R18DistinctRawClaims batch
  0 checkedEdges : All (L3R19EdgeClosure old protectLeft protectRight batch) batch
