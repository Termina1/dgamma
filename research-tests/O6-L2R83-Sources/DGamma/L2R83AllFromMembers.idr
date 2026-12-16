module DGamma.L2R83AllFromMembers

import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.List
import Data.List.Elem
import DGamma.L2R12PhaseAccepted

%default total
%unbound_implicits off

||| Reassemble the real accumulator-based library all, requiring acceptance
||| at every occurrence of the actual list, not just at a selected member.
export
0 allFromMembers : {a : Type} -> (predicate : a -> Bool) -> (items : List a) ->
  (0 each : (item : a) -> (0 member : Elem item items) -> predicate item = True) ->
  all predicate items = True
allFromMembers predicate [] each = Refl
allFromMembers predicate (item :: rest) each =
  trans (phaseAllFoldObserved predicate rest (predicate item))
    (trans (cong (\seen => seen && all predicate rest) (each item Here))
      (allFromMembers predicate rest (\later, member => each later (There member))))
