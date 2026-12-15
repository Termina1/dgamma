module DGamma.L2R68SplitAppendElem

import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Partition the actual membership proof, not another matching name.
||| If the same entry appears twice, the membership still fixes its side.
export
0 splitAppendElem : {a : Type} -> {x : a} -> (prefixRows, suffixRows : List a) ->
  (0 actual : Elem x (prefixRows ++ suffixRows)) -> Either (Elem x prefixRows) (Elem x suffixRows)
splitAppendElem [] suffixRows actual = Right actual
splitAppendElem (_ :: prefixRows) suffixRows Here = Left Here
splitAppendElem (_ :: prefixRows) suffixRows (There later) = case splitAppendElem prefixRows suffixRows later of
  Left earlier => Left (There earlier)
  Right inSuffix => Right inSuffix
