module DGamma.R253WordChoices

import Data.List

%default total
%unbound_implicits off

||| Enumerate labels only; this procedure does not construct an execution.
public export
r253WordChoices : {item : Type} -> (item -> Bool) -> (item -> Bool) -> List item -> List (List item)
r253WordChoices leftOK rightOK [] = []
r253WordChoices leftOK rightOK [one] = []
r253WordChoices leftOK rightOK (left :: right :: tail) =
  case leftOK left && rightOK right of
    True => (right :: left :: tail) :: map (left ::) (r253WordChoices leftOK rightOK (right :: tail))
    False => map (left ::) (r253WordChoices leftOK rightOK (right :: tail))
