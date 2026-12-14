module DGamma.L2R62SameNativePairCuts

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Determinism identifies both actual cuts of the unchanged leading
||| pair when the two tapes share its source. Its conclusion does not
||| identify any later suffix, nor compare undo closures separately.
export
0 sameNativePairCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (0 before, openedL, openedR, finishedL, finishedR : SystemState name key value world error) ->
  (0 beganL : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LBegin actor) before = Just (LBeginTag, openedL)) ->
  (0 beganR : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LBegin actor) before = Just (LBeginTag, openedR)) ->
  (0 doneL : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LAdvance actor) openedL = Just (LFinishTag, finishedL)) ->
  (0 doneR : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (LAdvance actor) openedR = Just (LFinishTag, finishedR)) ->
  (openedL = openedR, finishedL = finishedR)
sameNativePairCuts {name} {key} {world} {error} {value} ne ke actor before openedL openedR finishedL finishedR beganL beganR doneL doneR =
  (opened, cong snd (justInjective (trans (sym (replace
    {p = \s => checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (LAdvance actor) s = Just (LFinishTag, finishedL)}
    opened doneL)) doneR)))
  where
    0 opened : openedL = openedR
    opened = cong snd (justInjective (trans (sym beganL) beganR))
