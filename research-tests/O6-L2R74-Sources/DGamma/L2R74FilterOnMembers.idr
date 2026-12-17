module DGamma.L2R74FilterOnMembers

import Data.List
import Data.List.Elem
import DGamma.L2R22GroupMeasure

%default total
%unbound_implicits off

||| Extensionality of a finite filter, requiring agreement only on its
||| actual rows. Retains the exact order and multiplicity.
export
0 filterOnMembers : {a : Type} -> (old, new : a -> Bool) -> (rows : List a) ->
  (0 each : (e : a) -> (0 present : Elem e rows) -> old e = new e) -> filter old rows = filter new rows
filterOnMembers old new [] each = Refl
filterOnMembers old new (row :: rows) each = consume (old row) Refl
  where
    0 consume : (bit : Bool) -> (0 seen : old row = bit) -> filter old (row :: rows) = filter new (row :: rows)
    consume False seen = trans (filterObservedHead old row rows False seen)
      (trans (filterOnMembers old new rows (\e, present => each e (There present)))
        (sym (filterObservedHead new row rows False (trans (sym (each row Here)) seen))))
    consume True seen = trans (filterObservedHead old row rows True seen)
      (trans (cong (row ::) (filterOnMembers old new rows (\e, present => each e (There present))))
        (sym (filterObservedHead new row rows True (trans (sym (each row Here)) seen))))
