module DGamma.R252BringToFront

import DGamma.R252AppendRoute
import DGamma.R252OrderRoute
import DGamma.R252PrefixRoute
import Decidable.Equality

%default total
%unbound_implicits off

||| Find the first matching owner and request one adjacent transposition
||| for each owner crossed. Failure means the requested head was not found
||| by this scan; the resulting route still owns no operational safety.
public export
r252BringToFront : {name : Type} -> (eq : DecEq name) -> (wanted : name) -> (source : List name) ->
  Maybe (rest : List name ** R252OrderRoute name source (wanted :: rest))
r252BringToFront eq wanted [] = Nothing
r252BringToFront eq wanted (head :: tail) = case decEq @{eq} head wanted of
  Yes Refl => Just (tail ** R252OrderDone)
  No different => case r252BringToFront eq wanted tail of
    Nothing => Nothing
    Just (rest ** route) => Just ((head :: rest) ** r252AppendRoute (r252PrefixRoute head route)
      (R252OrderNext (wanted :: head :: rest) R252OrderDone))
