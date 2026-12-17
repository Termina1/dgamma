module DGamma.R252PlanOrderRoute

import DGamma.R252AppendRoute
import DGamma.R252BringToFront
import DGamma.R252OrderRoute
import DGamma.R252PrefixRoute
import Decidable.Equality

%default total
%unbound_implicits off

||| Deterministic plan from two actual words. Settle the desired prefix
||| left to right, preserving the previous prefix in each next request.
||| No attempt to backtrack after a refusal or certify native eligibility.
public export
r252PlanOrderRoute : {name : Type} -> (eq : DecEq name) -> (source, target : List name) ->
  Maybe (R252OrderRoute name source target)
r252PlanOrderRoute eq [] [] = Just R252OrderDone
r252PlanOrderRoute eq (_ :: _) [] = Nothing
r252PlanOrderRoute eq source (head :: tail) = case r252BringToFront eq head source of
  Nothing => Nothing
  Just (remaining ** move) => case r252PlanOrderRoute eq remaining tail of
    Nothing => Nothing
    Just rest => Just (r252AppendRoute move (r252PrefixRoute head rest))
