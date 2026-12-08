module DGamma.L2R29Projection

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R19IndexedCore
import DGamma.L2R22GroupMeasure
import DGamma.L2R28MoveInventory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Filtering by either class of a binary label predicate preserves its
||| order across one adjacent exchange OF OPPOSITE classes.
export
0 oppositeClassSwapKeepsFilter : {a : Type} -> (test : a -> Bool) ->
  (pre : List a) -> (one, two : a) -> (post : List a) ->
  (bit : Bool) -> (0 first : test one = bit) -> (0 next : test two = not bit) ->
  filter test (pre ++ one :: two :: post) = filter test (pre ++ two :: one :: post)
oppositeClassSwapKeepsFilter {a} test pre one two post bit first next =
  trans (filterAppend test pre (one :: two :: post))
    (trans (cong (filter test pre ++) (localEqual bit first next)) (sym (filterAppend test pre (two :: one :: post))))
  where
    0 localEqual : (seen : Bool) -> (0 l : test one = seen) -> (0 r : test two = not seen) ->
      filter test (one :: two :: post) = filter test (two :: one :: post)
    localEqual False l r = trans (filterObservedHead test one (two :: post) False l)
      (trans (filterObservedHead test two post True r) (sym (trans (filterObservedHead test two (one :: post) True r)
        (cong (two ::) (filterObservedHead test one post False l)))))
    localEqual True l r = trans (filterObservedHead test one (two :: post) True l)
      (trans (cong (one ::) (filterObservedHead test two post False r)) (sym (trans (filterObservedHead test two (one :: post) False r)
        (filterObservedHead test one post True l))))
