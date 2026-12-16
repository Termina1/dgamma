module DGamma.L2R104WordAt

import Data.List

%default total
%unbound_implicits off

||| Observation at a physical ordinal, including an explicit outside value.
public export
wordAt : {a : Type} -> Nat -> List a -> Maybe a
wordAt _ [] = Nothing
wordAt Z (x :: _) = Just x
wordAt (S slot) (_ :: tail) = wordAt slot tail
