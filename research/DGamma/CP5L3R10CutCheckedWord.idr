module DGamma.CP5L3R10CutCheckedWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Split an existing checked action word at a specified physical cut. Both
||| pieces retain their actual indexed states and rule checks. The equality
||| recombines native transitions, not re-executed or printed actions.
public export
0 l3r10CutCheckedWord :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (site : Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  Maybe (cut : SystemState Nat Void (const Unit) Unit Void **
    earlier : Transitions first cut ** later : Transitions cut end **
    (L3R7CheckedWord nameEq keyEq (take site word) earlier,
      L3R7CheckedWord nameEq keyEq (drop site word) later,
      transitionCount earlier = site, appendTransitions earlier later = tape))
l3r10CutCheckedWord {first} {tape} Z checked = Just (first ** NoTransitions ** tape ** (L3R7CheckedEnd, checked, Refl, Refl))
l3r10CutCheckedWord (S site) L3R7CheckedEnd = Nothing
l3r10CutCheckedWord {nameEq} {keyEq} (S site) (L3R7CheckedNext action tag checked actions tail checkedTail) =
  case l3r10CutCheckedWord site checkedTail of
    Nothing => Nothing
    Just (cut ** (earlier ** (later ** (checkedEarlier, checkedLater, count, split)))) =>
      Just (cut ** MoreTransitions (Fired nameEq keyEq action tag checked) earlier ** later **
        (L3R7CheckedNext action tag checked (take site actions) earlier checkedEarlier, checkedLater,
          cong S count, cong (MoreTransitions (Fired nameEq keyEq action tag checked)) split))
