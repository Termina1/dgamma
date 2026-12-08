module DGamma.CP5R216DeletionOrder

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19CartesianLengthSpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 sourceSuccessorOrdinal : (base : Maybe Nat) -> (at : Nat) -> map S base = Just at ->
  (prior : Nat ** (base = Just prior, at = S prior))
sourceSuccessorOrdinal Nothing at Refl impossible
sourceSuccessorOrdinal (Just before) _ Refl = (before ** (Refl, Refl))

||| A generation-aware subsequence never reverses two *retained* coordinates.
||| This does not claim existence of a retained coordinate for any source hit.
export
0 retainedSubsequenceStrict :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {p, q, r, s : SystemState name key value world error} -> {source : Transitions p q} -> {target : Transitions r s} ->
  {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
  {clock : Nat} -> {live : GenerationEnvironment name} ->
  (subseq : GenerationActionSubsequence nameEq deletable clock live source target) ->
  (i, j, oi, oj : Nat) -> generationSubsequenceSourceOrdinal subseq i = Just oi ->
  generationSubsequenceSourceOrdinal subseq j = Just oj -> LT i j -> LT oi oj
retainedSubsequenceStrict GenerationActionSubsequenceEnd i j oi oj first late ordered = void (case first of Refl impossible)
retainedSubsequenceStrict (KeepGenerationAction s ss t ts outside labelled rest) Z Z oi oj first second earlier = void (case earlier of LTESucc contra impossible)
retainedSubsequenceStrict (KeepGenerationAction s ss t ts outside labelled rest) (S i) Z oi oj first second earlier = void (case earlier of LTESucc contra impossible)
retainedSubsequenceStrict (KeepGenerationAction s ss t ts outside labelled rest) Z (S j) oi oj first later ordered =
  case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal rest j) oj later of
    (prior ** (observed, out)) => replace {p = \n => LT n oj} (justInjective first)
      (replace {p = LT Z} (sym out) (LTESucc LTEZero))
retainedSubsequenceStrict (KeepGenerationAction s ss t ts outside labelled rest) (S i) (S j) oi oj first second (LTESucc earlier) =
  case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal rest i) oi first of
    (before ** (firstExact, earlyOut)) =>
      case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal rest j) oj second of
        (after ** (secondExact, lateOut)) => replace {p = \n => LT n oj} (sym earlyOut)
          (replace {p = LT (S before)} (sym lateOut)
            (LTESucc (retainedSubsequenceStrict rest i j before after firstExact secondExact earlier)))
retainedSubsequenceStrict (DeleteGenerationAction step tail omitted rest) i j oi oj first second earlier =
  case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal rest i) oi first of
    (before ** (firstExact, earlyOut)) =>
      case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal rest j) oj second of
        (after ** (secondExact, lateOut)) => replace {p = \n => LT n oj} (sym earlyOut)
          (replace {p = LT (S before)} (sym lateOut)
            (LTESucc (retainedSubsequenceStrict rest i j before after firstExact secondExact earlier)))

0 retainedSubsequenceBounds :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {p, q, r, s : SystemState name key value world error} -> {source : Transitions p q} -> {target : Transitions r s} ->
  {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
  {clock : Nat} -> {live : GenerationEnvironment name} ->
  (subseq : GenerationActionSubsequence nameEq deletable clock live source target) ->
  (at, origin : Nat) -> generationSubsequenceSourceOrdinal subseq at = Just origin ->
  (LT at (transitionCount target), LT origin (transitionCount source))
retainedSubsequenceBounds GenerationActionSubsequenceEnd at origin exact = void (case exact of Refl impossible)
retainedSubsequenceBounds (KeepGenerationAction s ss t ts outside labelled rest) Z _ Refl = (LTESucc LTEZero, LTESucc LTEZero)
retainedSubsequenceBounds (KeepGenerationAction s ss t ts outside labelled rest) (S j) origin exact =
  case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal rest j) origin exact of
    (prior ** (observed, out)) => case retainedSubsequenceBounds rest j prior observed of
      (targetLT, sourceLT) => (LTESucc targetLT, replace {p = \n => LT n (S (transitionCount ss))} (sym out) (LTESucc sourceLT))
retainedSubsequenceBounds (DeleteGenerationAction step tail omitted rest) j origin exact =
  case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal rest j) origin exact of
    (prior ** (observed, out)) => case retainedSubsequenceBounds rest j prior observed of
      (targetLT, sourceLT) => (targetLT, replace {p = \n => LT n (S (transitionCount tail))} (sym out) (LTESucc sourceLT))

0 sameOffsetStrict : (base, a, b : Nat) -> (LT a b -> LT (base + a) (base + b), LT (base + a) (base + b) -> LT a b)
sameOffsetStrict Z a b = (id, id)
sameOffsetStrict (S p) a b = (\earlier => LTESucc (fst (sameOffsetStrict p a b) earlier),
  \earlier => case earlier of LTESucc smaller => snd (sameOffsetStrict p a b) smaller)

0 beforeLaterSegment : (i, start, j : Nat) -> LT i start -> LT i (start + j)
beforeLaterSegment i start j above = Control.Relation.transitive above (lteAddRight {m = j} start)

0 beforeAfterOffset : (base, i, size, j : Nat) -> LT i size -> LT (base + i) ((base + size) + j)
beforeAfterOffset base i size j earlier = replace {p = LT (base + i)} (plusAssociative base size j)
  (fst (sameOffsetStrict base i (size + j)) (beforeLaterSegment i size j earlier))
