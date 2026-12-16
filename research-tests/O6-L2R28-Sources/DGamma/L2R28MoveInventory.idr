module DGamma.L2R28MoveInventory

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
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a necessary label test: no admitted crossing constructor can
||| cross a root insert, irrespective of the recorded native source.
export
0 crossingNotRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {root : name} -> {before : SystemState name key value world error} ->
  {action : Action name key value world error} ->
  AdmittedCrossing ne root before action -> isNativeRootBirth action = False
crossingNotRoot {action = OInsert _ Root _} (CrossLifecycle seen equation accepted foreign) =
  void (absurd (trans equation accepted))
crossingNotRoot {action = OInsert _ (ChildOf _) _} (CrossLifecycle _ _ _ _) = Refl
crossingNotRoot {action = ORetire _} (CrossLifecycle _ _ _ _) = Refl
crossingNotRoot {action = ORemove _} (CrossLifecycle _ _ _ _) = Refl
crossingNotRoot {action = LBegin _} (CrossLifecycle _ _ _ _) = Refl
crossingNotRoot {action = LAdvance _} (CrossLifecycle _ _ _ _) = Refl
crossingNotRoot {action = LDivert _} (CrossLifecycle _ _ _ _) = Refl
crossingNotRoot {action = LLeave _} (CrossLifecycle _ _ _ _) = Refl
crossingNotRoot {action = LUnload _} (CrossLifecycle _ _ _ _) = Refl
crossingNotRoot (CrossChildInsert _) = Refl
crossingNotRoot (CrossChildRetire _ _ _ _) = Refl
crossingNotRoot (CrossChildRemove _ _ _ _) = Refl

||| Enumerate every adjacent label swap in which a root heads left, and
||| the crossed label is not a root birth. Actual admissibility is stronger.
public export
rootSwapChoices : {name, key, world, error : Type} -> {value : key -> Type} ->
  List (Action name key value world error) -> List (List (Action name key value world error))
rootSwapChoices [] = []
rootSwapChoices [_] = []
rootSwapChoices (crossed :: born :: suffix) =
  case (isNativeRootBirth crossed, isNativeRootBirth born) of
    (False, True) => (born :: crossed :: suffix) :: map (crossed ::) (rootSwapChoices (born :: suffix))
    _ => map (crossed ::) (rootSwapChoices (born :: suffix))

||| Read the checked move's two physical labels at its recorded adjacent
||| cut. This projects observations, rather than generating a successor.
export
0 admittedPairAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldLast, newLast : SystemState name key value world error} ->
  {old : Transitions initial oldLast} -> {new : Transitions initial newLast} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  (step : AdmittedDistanceMove name key world error value ne ke oldTrail newTrail) ->
  (map isNativeRootBirth (head' (drop (length (prefixWord step)) (nativeActionWord oldTrail))) = Just False,
   map isNativeRootBirth (head' (drop (S (length (prefixWord step))) (nativeActionWord oldTrail))) = Just True)
admittedPairAtCut step = case readPair (prefixWord step) (crossedAction step)
  (OInsert (movedRoot step) Root (movedComponent step)) (suffixWord step) of
    (first, next) =>
      (trans (cong (map isNativeRootBirth . head' . drop (length (prefixWord step))) (oldWordExact step))
        (trans (cong (map isNativeRootBirth) first) (cong Just (crossingNotRoot (crossingAdmitted step)))),
       trans (cong (map isNativeRootBirth . head' . drop (S (length (prefixWord step)))) (oldWordExact step))
        (cong (map isNativeRootBirth) next))
  where
    0 readPair : (pre : List (Action name key value world error)) ->
      (one, two : Action name key value world error) -> (post : List (Action name key value world error)) ->
      (head' (drop (length pre) (pre ++ one :: two :: post)) = Just one,
       head' (drop (S (length pre)) (pre ++ one :: two :: post)) = Just two)
    readPair [] one two post = (Refl, Refl)
    readPair (_ :: pre) one two post = readPair pre one two post
