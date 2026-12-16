module DGamma.CP5L3R65MemberPositive

import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

public export
0 l3r65MemberPositive :
  {a : Type} -> {letter : a} -> {word : List a} -> Elem letter word -> Not (length word = Z)
l3r65MemberPositive Here Refl impossible
l3r65MemberPositive (There _) Refl impossible
