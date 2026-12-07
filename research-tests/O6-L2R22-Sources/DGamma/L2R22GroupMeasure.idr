module DGamma.L2R22GroupMeasure

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.EqOrd
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R21Group
import Data.Bool
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume an observed list guard before reducing the filter. Keeping the
||| test opaque here avoids reducing its delayed right operand in the proof.
export
0 filterObservedHead : {a : Type} -> (test : a -> Bool) -> (head : a) -> (tail : List a) ->
  (observed : Bool) -> (0 known : test head = observed) ->
  filter test (head :: tail) = (if observed then head :: filter test tail else filter test tail)
filterObservedHead test head tail False known = rewrite known in Refl
filterObservedHead test head tail True known = rewrite known in Refl

||| Both head tests are consumed separately, before the next test reduces.
export
0 filterObservedTwo : {a : Type} -> (test : a -> Bool) -> (first, second : a) ->
  (observedFirst, observedSecond : Bool) ->
  (0 firstKnown : test first = observedFirst) -> (0 secondKnown : test second = observedSecond) ->
  filter test [first, second] =
    ((if observedFirst then [first] else []) ++ (if observedSecond then [second] else []))
filterObservedTwo test first second False False firstKnown secondKnown =
  trans (filterObservedHead test first [second] False firstKnown) (filterObservedHead test second [] False secondKnown)
filterObservedTwo test first second False True firstKnown secondKnown =
  trans (filterObservedHead test first [second] False firstKnown) (filterObservedHead test second [] True secondKnown)
filterObservedTwo test first second True False firstKnown secondKnown =
  trans (filterObservedHead test first [second] True firstKnown) (cong (first ::) (filterObservedHead test second [] False secondKnown))
filterObservedTwo test first second True True firstKnown secondKnown =
  trans (filterObservedHead test first [second] True firstKnown) (cong (first ::) (filterObservedHead test second [] True secondKnown))
