module DGamma.CP5L3R62LengthSnoc

import Data.List

%default total
%unbound_implicits off

public export
0 l3r62LengthSnoc : {item : Type} -> (items : List item) -> (last : item) ->
  length (items ++ [last]) = S (length items)
l3r62LengthSnoc [] _ = Refl
l3r62LengthSnoc (_ :: rest) last = cong S (l3r62LengthSnoc rest last)
