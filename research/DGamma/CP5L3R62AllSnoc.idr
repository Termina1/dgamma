module DGamma.CP5L3R62AllSnoc

import Data.List
import Data.List.Quantifiers

%default total
%unbound_implicits off

public export
0 l3r62AllSnoc : {item : Type} -> {tests : item -> Type} -> {items : List item} -> {last : item} ->
  All tests items -> tests last -> All tests (items ++ [last])
l3r62AllSnoc [] witness = [witness]
l3r62AllSnoc (first :: rest) witness = first :: l3r62AllSnoc rest witness
