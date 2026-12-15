module DGamma.R268CompareAt

import Control.Relation
import Data.Nat

%default total
%unbound_implicits off

||| Distinguish exact coincidence from either strict physical ordering.
public export
r268CompareAt : (at, boundary : Nat) -> Either (LT at boundary) (Either (at = boundary) (LT boundary at))
r268CompareAt at boundary = case isLT at boundary of
  Yes before => Left before
  No notBefore => case isLT boundary at of
    Yes after => Right (Right after)
    No notAfter => Right (Left (antisymmetric (notLTImpliesGTE notAfter) (notLTImpliesGTE notBefore)))
