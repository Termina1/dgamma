module DGamma.R252PrefixRoute

import DGamma.R252OrderRoute

%default total
%unbound_implicits off

||| Keep one previously settled owner fixed in every requested word.
public export
r252PrefixRoute : {name : Type} -> {before, after : List name} -> (fixed : name) ->
  R252OrderRoute name before after -> R252OrderRoute name (fixed :: before) (fixed :: after)
r252PrefixRoute fixed R252OrderDone = R252OrderDone
r252PrefixRoute fixed (R252OrderNext middle rest) =
  R252OrderNext (fixed :: middle) (r252PrefixRoute fixed rest)
