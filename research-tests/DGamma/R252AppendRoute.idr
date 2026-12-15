module DGamma.R252AppendRoute

import DGamma.R252OrderRoute

%default total
%unbound_implicits off

||| Concatenate requested words at the identical middle index, without
||| claiming that either part is executable on a native tape.
public export
r252AppendRoute : {name : Type} -> {before, middle, after : List name} ->
  R252OrderRoute name before middle -> R252OrderRoute name middle after -> R252OrderRoute name before after
r252AppendRoute R252OrderDone right = right
r252AppendRoute (R252OrderNext next rest) right = R252OrderNext next (r252AppendRoute rest right)
