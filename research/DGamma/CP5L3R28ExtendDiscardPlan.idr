module DGamma.CP5L3R28ExtendDiscardPlan

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R12DiscardPlan
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift a raw discard plan over newly appended actions. Every earlier
||| closing witness still points to the same original physical word site.
public export
0 l3r28ExtendDiscardPlan : {nameEq : DecEq Nat} ->
  {start, cut, end : Nat} -> {startIndex, cutIndex, endIndex : RegistrationIndexState Nat} ->
  {lead, extension : List (Action Nat Void (const Unit) Unit Void)} ->
  L3R12DiscardPlan nameEq start startIndex lead cut cutIndex [] ->
  L3R12DiscardPlan nameEq cut cutIndex extension end endIndex [] ->
  L3R12DiscardPlan nameEq start startIndex (lead ++ extension) end endIndex []
l3r28ExtendDiscardPlan L3R12PlanEnd second = second
l3r28ExtendDiscardPlan (L3R12PlanSkip ordinary rest) second =
  L3R12PlanSkip ordinary (l3r28ExtendDiscardPlan rest second)
l3r28ExtendDiscardPlan {extension} (L3R12PlanDrop activation opened closes rest) second =
  L3R12PlanDrop activation opened (liftClosing closes extension) (l3r28ExtendDiscardPlan rest second)
  where
    0 liftClosing : {entry : Type} -> {word : List entry} -> {act : entry} -> {site : Nat} ->
      L3R10WordSite site word act -> (added : List entry) -> L3R10WordSite site (word ++ added) act
    liftClosing L3R10WordHead added = L3R10WordHead
    liftClosing (L3R10WordTail old) added = L3R10WordTail (liftClosing old added)
