module DGamma.R278PrependTailMember

import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Insert a membership into the tail of a concrete list decomposition.
||| This embeds the given position even if the label occurs in the prefix.
public export
0 r278PrependTailMember : {item : Type} -> {selected : item} ->
  (leading : List item) -> {trailing : List item} -> Elem selected trailing -> Elem selected (leading ++ trailing)
r278PrependTailMember [] member = member
r278PrependTailMember (_ :: rest) member = There (r278PrependTailMember rest member)
