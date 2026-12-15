module DGamma.CP5L3R12ComposeDiscardPlan

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12DiscardPlan
import Decidable.Equality

%default total
%unbound_implicits off

||| Joining the actual indexed cut cannot invalidate a Drop's close site:
||| neither input changes the raw remainder seen from that Drop.
public export
0 l3r12ComposeDiscardPlan : {nameEq : DecEq Nat} ->
  {startAt, cutAt, endAt : Nat} -> {startIndex, cutIndex, endIndex : RegistrationIndexState Nat} ->
  {word, cutWord, endWord : List (Action Nat Void (const Unit) Unit Void)} ->
  L3R12DiscardPlan nameEq startAt startIndex word cutAt cutIndex cutWord ->
  L3R12DiscardPlan nameEq cutAt cutIndex cutWord endAt endIndex endWord ->
  L3R12DiscardPlan nameEq startAt startIndex word endAt endIndex endWord
l3r12ComposeDiscardPlan L3R12PlanEnd second = second
l3r12ComposeDiscardPlan (L3R12PlanSkip ordinary rest) second =
  L3R12PlanSkip ordinary (l3r12ComposeDiscardPlan rest second)
l3r12ComposeDiscardPlan (L3R12PlanDrop activation activated closes rest) second =
  L3R12PlanDrop activation activated closes (l3r12ComposeDiscardPlan rest second)
