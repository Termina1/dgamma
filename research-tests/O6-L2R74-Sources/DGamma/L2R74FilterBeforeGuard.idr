module DGamma.L2R74FilterBeforeGuard

import Data.List
import DGamma.L2R22GroupMeasure

%default total
%unbound_implicits off

||| Factor the earlier-position gate before running the anchor comparator.
||| This finite identity observes actual booleans; it assumes no order.
export
0 filterBeforeGuard : {a : Type} -> (before, test : a -> Bool) -> (rows : List a) ->
  filter (\e => before e && test e) rows = filter test (filter before rows)
filterBeforeGuard before test [] = Refl
filterBeforeGuard before test (row :: rows) =
  consume (before row) (test row) Refl Refl
  where
    0 consume : (prior, accepted : Bool) -> (0 readBefore : before row = prior) -> (0 readTest : test row = accepted) ->
      filter (\e => before e && test e) (row :: rows) = filter test (filter before (row :: rows))
    consume False accepted readBefore readTest = trans
      (filterObservedHead (\e => before e && test e) row rows False (rewrite readBefore in Refl))
      (trans (filterBeforeGuard before test rows) (sym (cong (filter test) (filterObservedHead before row rows False readBefore))))
    consume True False readBefore readTest = trans
      (filterObservedHead (\e => before e && test e) row rows False (rewrite readBefore in readTest))
      (trans (filterBeforeGuard before test rows) (sym (trans
        (cong (filter test) (filterObservedHead before row rows True readBefore))
        (filterObservedHead test row (filter before rows) False readTest))))
    consume True True readBefore readTest = trans
      (filterObservedHead (\e => before e && test e) row rows True (rewrite readBefore in readTest))
      (trans (cong (row ::) (filterBeforeGuard before test rows)) (sym (trans
        (cong (filter test) (filterObservedHead before row rows True readBefore))
        (filterObservedHead test row (filter before rows) True readTest))))
