module DGamma.R254DistinctHeadPair

import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| First differing heads of two actual roster words. Not a block selector.
public export
r254DistinctHeadPair : {item : Type} -> DecEq item -> List item -> List item -> Maybe (item, item)
r254DistinctHeadPair eq (left :: leftTail) (right :: rightTail) =
  case decEq @{eq} left right of
    Yes same => r254DistinctHeadPair eq leftTail rightTail
    No different => Just (left, right)
r254DistinctHeadPair eq [] right = Nothing
r254DistinctHeadPair eq (_ :: _) [] = Nothing
