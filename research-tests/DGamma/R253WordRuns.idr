module DGamma.R253WordRuns

import DGamma.R253WordChoices
import Data.List

%default total
%unbound_implicits off

||| Exhaust the bounded label-only search. No choice from this search is
||| ever used to supply a concrete intermediate state or transition.
public export
r253WordRuns : {item : Type} -> (item -> Bool) -> (item -> Bool) -> Nat -> List item -> List (List item)
r253WordRuns leftOK rightOK Z source = [source]
r253WordRuns leftOK rightOK (S rest) source =
  concatMap (r253WordRuns leftOK rightOK rest) (r253WordChoices leftOK rightOK source)
