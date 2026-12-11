module DGamma.R223Lockstep

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native runs visit the same before/after states at each physical step.
||| The two step witnesses are retained separately, and only their action
||| and rule tag are compared. No equality of Fired proof terms is implied.
public export
data NativeLockstep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  Transitions first leftEnd -> Transitions first rightEnd -> Type where
  NativeTogetherEnd : NativeLockstep NoTransitions NoTransitions
  NativeTogether :
    {name, key, world, error : Type} -> {value : key -> Type} ->

    {first, middle, leftEnd, rightEnd : SystemState name key value world error} ->
    (left : Transition first middle) -> (right : Transition first middle) ->
    (ls : Transitions middle leftEnd) -> (rs : Transitions middle rightEnd) ->
    (0 sameAction : transitionAction left = transitionAction right) ->
    (0 sameTag : transitionTag left = transitionTag right) ->
    NativeLockstep ls rs ->
    NativeLockstep (MoreTransitions left ls) (MoreTransitions right rs)

||| Two native dictionary-aligned runs consuming one word are pointwise
||| locked to the evaluator's unique observed state and tag at every step.
export
0 lockstepFromAlignedWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  macroNativeWord left = macroNativeWord right -> NativeLockstep left right
lockstepFromAlignedWord nameEq keyEq AlignedEnd AlignedEnd _ = NativeTogetherEnd
lockstepFromAlignedWord nameEq keyEq AlignedEnd (AlignedStep _ _ _ _ _) words = case words of Refl impossible
lockstepFromAlignedWord nameEq keyEq (AlignedStep _ _ _ _ _) AlignedEnd words = case words of Refl impossible
lockstepFromAlignedWord {name} {key} {world} {error} {value} nameEq keyEq
  (AlignedStep {first} {middle = leftMiddle} a at ae leftTail leftAligned)
  (AlignedStep {middle = rightMiddle} {finalState = rightEnd} b bt be rightTail rightAligned) words =
  case split words of
    (labels, tails) => case justInjective (trans (sym ae)
      (trans (cong (\c => checkedApplyAction @{nameEq} @{keyEq} c first) labels) be)) of
        step => joinOnState (cong Builtin.snd step) (Fired nameEq keyEq b bt be)
          rightTail rightAligned labels (cong Builtin.fst step) tails
  where
    0 split : {x, y : Action name key value world error} ->
      {xs, ys : List (Action name key value world error)} ->
      x :: xs = y :: ys -> (x = y, xs = ys)
    split Refl = (Refl, Refl)

    0 joinOnState :
      {next : SystemState name key value world error} ->
      (leftMiddle = next) ->
      (step : Transition first next) -> (rest : Transitions next rightEnd) ->
      AlignedTransitions name key world error value nameEq keyEq rest ->
      a = transitionAction step -> at = transitionTag step ->
      macroNativeWord leftTail = macroNativeWord rest ->
      NativeLockstep (MoreTransitions (Fired nameEq keyEq a at ae) leftTail)
        (MoreTransitions step rest)
    joinOnState Refl step rest aligned labels tags tails =
      NativeTogether (Fired nameEq keyEq a at ae) step leftTail rest labels tags
        (lockstepFromAlignedWord nameEq keyEq leftAligned aligned tails)

||| Reversing the correspondence does not reverse time in either trace.
export
0 lockstepSym :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  NativeLockstep left right -> NativeLockstep right left
lockstepSym NativeTogetherEnd = NativeTogetherEnd
lockstepSym (NativeTogether l r ls rs a t tail) =
  NativeTogether r l rs ls (sym a) (sym t) (lockstepSym tail)
