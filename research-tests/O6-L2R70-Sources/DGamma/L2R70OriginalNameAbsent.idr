module DGamma.L2R70OriginalNameAbsent

import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R53ReadySource
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66OriginalDeclarations
import DGamma.L2R66RosterHasName
import DGamma.L2R66RosterMissing

%default total
%unbound_implicits off

||| Read absence at the actual original input endpoint. A caller computes
||| only the query on that endpoint's independently checked declarations.
export
0 originalNameAbsent : (wanted : Nat) ->
  (0 absent : rosterHasName (fst fixtureDictionaries) wanted [(5, [False]), (4, [True]), (3, []), (0, [])] = False) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} wanted (registry (publishingRootCut 2)) = Nothing
originalNameAbsent wanted absent = rosterMissing (fst fixtureDictionaries) wanted (registry (publishingRootCut 2))
  (trans (cong (rosterHasName (fst fixtureDictionaries) wanted) originalDeclarations) absent)
