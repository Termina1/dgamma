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

||| Both ordered projections survive every old move: neither the relative
||| order of root births nor the relative order of all other labels changes.
export
0 oldMovePreservesBothOrders : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  (step : AdmittedDistanceMove name key world error value ne ke oldTrail newTrail) ->
  (filter (not . isNativeRootBirth) (nativeActionWord oldTrail) = filter (not . isNativeRootBirth) (nativeActionWord newTrail),
   filter isNativeRootBirth (nativeActionWord oldTrail) = filter isNativeRootBirth (nativeActionWord newTrail))
oldMovePreservesBothOrders step =
  (trans (cong (filter (not . isNativeRootBirth)) (oldWordExact step))
    (trans (oppositeClassSwapKeepsFilter (not . isNativeRootBirth) (prefixWord step) (crossedAction step)
      (OInsert (movedRoot step) Root (movedComponent step)) (suffixWord step) True
      (cong not (crossingNotRoot (crossingAdmitted step))) Refl)
      (sym (cong (filter (not . isNativeRootBirth)) (newWordExact step)))),
   trans (cong (filter isNativeRootBirth) (oldWordExact step))
    (trans (oppositeClassSwapKeepsFilter isNativeRootBirth (prefixWord step) (crossedAction step)
      (OInsert (movedRoot step) Root (movedComponent step)) (suffixWord step) False
      (crossingNotRoot (crossingAdmitted step)) Refl)
      (sym (cong (filter isNativeRootBirth) (newWordExact step)))))

export
0 oldIterationPreservesBothOrders : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  DistanceIteration ne ke oldTrail newTrail ->
  (filter (not . isNativeRootBirth) (nativeActionWord oldTrail) = filter (not . isNativeRootBirth) (nativeActionWord newTrail),
   filter isNativeRootBirth (nativeActionWord oldTrail) = filter isNativeRootBirth (nativeActionWord newTrail))
oldIterationPreservesBothOrders (IterationDone _) = (Refl, Refl)
oldIterationPreservesBothOrders (IterationMove move tail) = case oldMovePreservesBothOrders move of
  (internal, roots) => case oldIterationPreservesBothOrders tail of
    (laterInternal, laterRoots) => (trans internal laterInternal, trans roots laterRoots)
