module DGamma.CP5L3R10OrderedNativeSites

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10WordSite
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Pair two ordered positions in one real native tape. The second is read
||| from the suffix of the very first located action, not from an unrelated
||| reconstructed trace. The first retains its original physical ordinal.
public export
0 l3r10OrderedNativeSites :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  {earlySite, lateSite : Nat} -> {early, late : Action Nat Void (const Unit) Unit Void} ->
  L3R7CheckedWord nameEq keyEq ops tape ->
  L3R10WordSite earlySite ops early -> L3R10WordSite lateSite ops late -> LT earlySite lateSite ->
  (located : LocatedActionOccurrence early tape **
    (locatedActionOrdinal located = earlySite, ActionOccurs late (afterActionOccurrence located)))
l3r10OrderedNativeSites L3R7CheckedEnd L3R10WordHead late ordered impossible
l3r10OrderedNativeSites L3R7CheckedEnd (L3R10WordTail _) late ordered impossible
l3r10OrderedNativeSites {nameEq} {keyEq} {first}
  (L3R7CheckedNext {middle} action tag checked ops tail word) L3R10WordHead late ordered =
  (MkLocatedActionOccurrence first middle NoTransitions (Fired nameEq keyEq action tag checked) tail Refl Refl **
    (Refl, orderedTail word late ordered))
  where
    0 occurrence : {start, finish : SystemState Nat Void (const Unit) Unit Void} ->
      {ops : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions start finish} ->
      {site : Nat} -> {chosen : Action Nat Void (const Unit) Unit Void} ->
      L3R7CheckedWord nameEq keyEq ops tape -> L3R10WordSite site ops chosen -> ActionOccurs chosen tape
    occurrence L3R7CheckedEnd L3R10WordHead impossible
    occurrence L3R7CheckedEnd (L3R10WordTail _) impossible
    occurrence (L3R7CheckedNext native rule eq restOps rest checkedRest) L3R10WordHead =
      ActionOccursHere (Fired nameEq keyEq native rule eq) rest Refl
    occurrence (L3R7CheckedNext native rule eq restOps rest checkedRest) (L3R10WordTail inRest) =
      ActionOccursLater (Fired nameEq keyEq native rule eq) rest (occurrence checkedRest inRest)

    0 orderedTail : {start, finish : SystemState Nat Void (const Unit) Unit Void} ->
      {ops : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions start finish} ->
      {firstAction, chosen : Action Nat Void (const Unit) Unit Void} -> {site : Nat} ->
      L3R7CheckedWord nameEq keyEq ops tape -> L3R10WordSite site (firstAction :: ops) chosen -> LT Z site ->
      ActionOccurs chosen tape
    orderedTail word L3R10WordHead ordered = case ordered of LTESucc _ impossible
    orderedTail word (L3R10WordTail later) ordered = occurrence word later
l3r10OrderedNativeSites {nameEq} {keyEq} {early} {first}
  (L3R7CheckedNext {middle} action tag checked ops tail word) (L3R10WordTail {site = earlierSite} earlyTail) late ordered = descend late ordered
  where
    0 descend : {site : Nat} -> {chosen : Action Nat Void (const Unit) Unit Void} ->
      L3R10WordSite site (action :: ops) chosen -> LT (S earlierSite) site ->
      (located : LocatedActionOccurrence early (MoreTransitions
        (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) tail) **
        (locatedActionOrdinal located = S earlierSite, ActionOccurs chosen (afterActionOccurrence located)))
    descend L3R10WordHead ordered = case ordered of LTESucc _ impossible
    descend (L3R10WordTail lateTail) ordered = case ordered of
      LTESucc smaller => case l3r10OrderedNativeSites word earlyTail lateTail smaller of
        (MkLocatedActionOccurrence cut target earlier event rest exact split ** (ordinal, close)) =>
          (MkLocatedActionOccurrence cut target (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) earlier)
            event rest exact (cong (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked)) split) ** (cong S ordinal, close))
