module DGamma.R237AlignedTapeIdentity

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Both edges use the *same* evaluator dictionaries and request. Compare
||| the total dependent checked observation, not arbitrary Fired witnesses.
public export
0 r237AlignedHeadIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (action : Action name key value world error) ->
  {first, left, right : SystemState name key value world error} -> {lt, rt : RuleTag} ->
  (0 le : checkedApplyAction @{nameEq} @{keyEq} action first = Just (lt, left)) ->
  (0 re : checkedApplyAction @{nameEq} @{keyEq} action first = Just (rt, right)) ->
  the (cut : SystemState name key value world error ** Transition first cut)
    (left ** Fired nameEq keyEq action lt le) = (right ** Fired nameEq keyEq action rt re)
r237AlignedHeadIdentity {name} {key} {world} {error} {value} nameEq keyEq action {first} {left} {right} {lt} {rt} le re =
  cong emit (totalObservation (lt, left) (rt, right) le re)
  where
    0 totalObservation : {kind : Type} -> {checked : Maybe kind} -> (l, r : kind) ->
      (0 p : checked = Just l) -> (0 q : checked = Just r) ->
      the (answer : kind ** checked = Just answer) (l ** p) = (r ** q)
    totalObservation _ _ Refl Refl = Refl

    0 emit : (answer : (RuleTag, SystemState name key value world error) **
        checkedApplyAction @{nameEq} @{keyEq} action first = Just answer) ->
      (cut : SystemState name key value world error ** Transition first cut)
    emit ((tag, next) ** exact) = (next ** Fired nameEq keyEq action tag exact)

||| With identical dictionaries, a common initial state and equal request
||| words determine the dependent native tape, including the end state.
||| This is stronger than (and not asserted for) bare NativeLockstep.
public export
0 r237AlignedWordIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  macroNativeWord left = macroNativeWord right ->
  the (end : SystemState name key value world error ** Transitions first end) (leftEnd ** left) = (rightEnd ** right)
r237AlignedWordIdentity nameEq keyEq AlignedEnd AlignedEnd _ = Refl
r237AlignedWordIdentity nameEq keyEq AlignedEnd (AlignedStep _ _ _ _ _) words = case words of Refl impossible
r237AlignedWordIdentity nameEq keyEq (AlignedStep _ _ _ _ _) AlignedEnd words = case words of Refl impossible
r237AlignedWordIdentity {name} {key} {world} {error} {value} nameEq keyEq
  (AlignedStep {first} {middle = lm} {finalState = leftEnd} a at ae leftTail lAligned)
  (AlignedStep {middle = rm} {finalState = rightEnd} b bt be rightTail rAligned) words =
  case uncons words of
    (one, rest) => afterRequest b one be rest
  where
    0 uncons : {x, y : Action name key value world error} -> {xs, ys : List (Action name key value world error)} ->
      x :: xs = y :: ys -> (x = y, xs = ys)
    uncons Refl = (Refl, Refl)

    0 afterHead : (headRight : (cut : SystemState name key value world error ** Transition first cut)) ->
      the (cut : SystemState name key value world error ** Transition first cut)
        (lm ** Fired nameEq keyEq a at ae) = headRight ->
      (rest : Transitions (DPair.fst headRight) rightEnd) ->
      AlignedTransitions name key world error value nameEq keyEq rest ->
      macroNativeWord leftTail = macroNativeWord rest ->
      the (end : SystemState name key value world error ** Transitions first end)
        (leftEnd ** MoreTransitions (Fired nameEq keyEq a at ae) leftTail) =
        (rightEnd ** MoreTransitions (DPair.snd headRight) rest)
    afterHead _ Refl rest aligned sameTail = cong extend
      (r237AlignedWordIdentity nameEq keyEq lAligned aligned sameTail)
      where
        0 extend : (end : SystemState name key value world error ** Transitions lm end) ->
          (end : SystemState name key value world error ** Transitions first end)
        extend (end ** tail) = (end ** MoreTransitions (Fired nameEq keyEq a at ae) tail)

    0 afterRequest : (actual : Action name key value world error) -> a = actual ->
      (0 eval : checkedApplyAction @{nameEq} @{keyEq} actual first = Just (bt, rm)) ->
      macroNativeWord leftTail = macroNativeWord rightTail ->
      the (end : SystemState name key value world error ** Transitions first end)
        (leftEnd ** MoreTransitions (Fired nameEq keyEq a at ae) leftTail) =
        (rightEnd ** MoreTransitions (Fired nameEq keyEq actual bt eval) rightTail)
    afterRequest _ Refl eval sameTail = afterHead (rm ** Fired nameEq keyEq a bt eval)
      (r237AlignedHeadIdentity nameEq keyEq a ae eval) rightTail rAligned sameTail
