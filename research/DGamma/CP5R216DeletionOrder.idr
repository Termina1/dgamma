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

||| The authentic D72 three-segment embedding preserves strict survivor
||| order. Deleted events have no required target occurrence here.
export
0 deletionEmbeddingStrict :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} -> {selected : name} ->
  {episode : LocatedClosedEpisode name key world error value nameEq keyEq selected original} ->
  {registered : List (RegistrationGeneration name)} -> {start : Nat} -> {live : GenerationEnvironment name} ->
  (result : DeletionResult name key world error value nameEq keyEq original selected episode registered start live) ->
  (i, j, oi, oj : Nat) -> DeletionSurvivingOrdinalEmbedding result i oi -> DeletionSurvivingOrdinalEmbedding result j oj ->
  LT i j -> LT oi oj
deletionEmbeddingStrict result i j oi oj (DeletionBeforeEmbedding l) (DeletionBeforeEmbedding r) earlier =
  retainedSubsequenceStrict (beforeDeletion result) i j oi oj l r earlier
deletionEmbeddingStrict result _ _ _ _
  (DeletionBeforeEmbedding {survivingOrdinal = li} {originalOrdinal = lo} l)
  (DeletionEpisodeEmbedding {originalOrdinal = ro} r) earlier =
  beforeLaterSegment lo (deletionOriginalBeforeCount result) ro (snd (retainedSubsequenceBounds (beforeDeletion result) li lo l))
deletionEmbeddingStrict result _ _ _ _
  (DeletionBeforeEmbedding {survivingOrdinal = li} {originalOrdinal = lo} l)
  (DeletionAfterEmbedding {originalOrdinal = ro} r) earlier =
  replace {p = LT lo} (plusAssociative (deletionOriginalBeforeCount result) (deletionOriginalEpisodeCount result) ro)
    (beforeLaterSegment lo (deletionOriginalBeforeCount result) (deletionOriginalEpisodeCount result + ro)
      (snd (retainedSubsequenceBounds (beforeDeletion result) li lo l)))
deletionEmbeddingStrict result _ _ _ _
  (DeletionEpisodeEmbedding {survivingOrdinal = li} l)
  (DeletionBeforeEmbedding {survivingOrdinal = ri} {originalOrdinal = ro} r) earlier =
  void (LTImpliesNotGTE earlier (lteSuccLeft (beforeLaterSegment ri (deletionSurvivingBeforeCount result) li
    (fst (retainedSubsequenceBounds (beforeDeletion result) ri ro r)))))
deletionEmbeddingStrict result _ _ _ _
  (DeletionEpisodeEmbedding {survivingOrdinal = li} {originalOrdinal = lo} l)
  (DeletionEpisodeEmbedding {survivingOrdinal = ri} {originalOrdinal = ro} r) earlier =
  fst (sameOffsetStrict (deletionOriginalBeforeCount result) lo ro)
    (retainedSubsequenceStrict (episodeDeletion result) li ri lo ro l r (snd (sameOffsetStrict (deletionSurvivingBeforeCount result) li ri) earlier))
deletionEmbeddingStrict result _ _ _ _
  (DeletionEpisodeEmbedding {survivingOrdinal = li} {originalOrdinal = lo} l)
  (DeletionAfterEmbedding {originalOrdinal = ro} r) earlier =
  beforeAfterOffset (deletionOriginalBeforeCount result) lo (deletionOriginalEpisodeCount result) ro
    (snd (retainedSubsequenceBounds (episodeDeletion result) li lo l))
deletionEmbeddingStrict result _ _ _ _
  (DeletionAfterEmbedding {survivingOrdinal = li} l)
  (DeletionBeforeEmbedding {survivingOrdinal = ri} {originalOrdinal = ro} r) earlier =
  void (LTImpliesNotGTE earlier (lteSuccLeft (replace {p = LT ri}
    (plusAssociative (deletionSurvivingBeforeCount result) (deletionSurvivingEpisodeCount result) li)
    (beforeLaterSegment ri (deletionSurvivingBeforeCount result) (deletionSurvivingEpisodeCount result + li)
      (fst (retainedSubsequenceBounds (beforeDeletion result) ri ro r))))))
deletionEmbeddingStrict result _ _ _ _
  (DeletionAfterEmbedding {survivingOrdinal = li} l)
  (DeletionEpisodeEmbedding {survivingOrdinal = ri} {originalOrdinal = ro} r) earlier =
  void (LTImpliesNotGTE earlier (lteSuccLeft (beforeAfterOffset (deletionSurvivingBeforeCount result) ri
    (deletionSurvivingEpisodeCount result) li (fst (retainedSubsequenceBounds (episodeDeletion result) ri ro r)))))
deletionEmbeddingStrict result _ _ _ _
  (DeletionAfterEmbedding {survivingOrdinal = li} {originalOrdinal = lo} l)
  (DeletionAfterEmbedding {survivingOrdinal = ri} {originalOrdinal = ro} r) earlier =
  fst (sameOffsetStrict (deletionOriginalBeforeCount result + deletionOriginalEpisodeCount result) lo ro)
    (retainedSubsequenceStrict (afterDeletion result) li ri lo ro l r
      (snd (sameOffsetStrict (deletionSurvivingBeforeCount result + deletionSurvivingEpisodeCount result) li ri) earlier))

0 chainStepEmbedding :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq source) ->
  (episode : DeletableClosingEpisode name key world error value nameEq keyEq source) ->
  (step : DeletionChainStep name key world error value protocol nameEq keyEq source premises episode) ->
  {action : Action name key value world error} -> (point : LocatedActionOccurrence action (survivingTrace (deletionResult step))) ->
  DeletionSurvivingOrdinalEmbedding (deletionResult step) (locatedActionOrdinal point)
    (locatedActionOrdinal (replayActionOrigin (deletionOccurrenceCorrespondence step) point))
chainStepEmbedding nameEq keyEq protocol source premises episode step point =
  replace {p = \correspondence => DeletionSurvivingOrdinalEmbedding (deletionResult step) (locatedActionOrdinal point)
    (locatedActionOrdinal (replayActionOrigin correspondence point))} (sym (deletionOccurrenceCorrespondenceExact step))
    (everySurvivingOccurrenceEmbedded (deletionStepOperationalOccurrenceFoldSpike nameEq keyEq protocol source premises episode
      (deletionResult step) (deletionProducerCapital step)) point)

||| Backwards maps of actual retained positions through the whole deletion
||| chain are strict, of any action kind, independently of the adjacent sort.
export
0 deletionChainOriginsStrict :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, lo, hi : SystemState name key value world error} -> {source : Transitions first lo} -> {target : Transitions first hi} ->
  (chain : ClosingFreeDeletionDerivation name key world error value protocol nameEq keyEq source target) ->
  {a, b : Action name key value world error} -> (early : LocatedActionOccurrence a target) -> (late : LocatedActionOccurrence b target) ->
  LT (locatedActionOrdinal early) (locatedActionOrdinal late) ->
  LT (locatedActionOrdinal (replayActionOrigin (closingFreeDeletionOccurrenceFold chain) early))
     (locatedActionOrdinal (replayActionOrigin (closingFreeDeletionOccurrenceFold chain) late))
deletionChainOriginsStrict nameEq keyEq protocol (ClosingFreeDeletionDone trace) early late earlier = earlier
deletionChainOriginsStrict nameEq keyEq protocol (ClosingFreeDeletionStep source premises episode step target rest) early late earlier =
  deletionEmbeddingStrict (deletionResult step) _ _ _ _
    (chainStepEmbedding nameEq keyEq protocol source premises episode step (replayActionOrigin (closingFreeDeletionOccurrenceFold rest) early))
    (chainStepEmbedding nameEq keyEq protocol source premises episode step (replayActionOrigin (closingFreeDeletionOccurrenceFold rest) late))
    (deletionChainOriginsStrict nameEq keyEq protocol rest early late earlier)

||| Decide whether a source coordinate is actually retained.  Returning its
||| target coordinate is a theorem about the scanned subsequence, not a
||| request for the caller to supply the desired destination location.
export
0 locateSubsequenceRetention :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {p, q, r, s : SystemState name key value world error} -> {source : Transitions p q} -> {target : Transitions r s} ->
  {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
  {clock : Nat} -> {live : GenerationEnvironment name} ->
  (subseq : GenerationActionSubsequence nameEq deletable clock live source target) -> (sourcePosition : Nat) ->
  Either ((n : Nat) -> Not (generationSubsequenceSourceOrdinal subseq n = Just sourcePosition))
    (position : Nat ** generationSubsequenceSourceOrdinal subseq position = Just sourcePosition)
locateSubsequenceRetention GenerationActionSubsequenceEnd sourcePosition = Left (\n, same => case same of Refl impossible)
locateSubsequenceRetention (KeepGenerationAction s ss t ts outside labelled rest) Z = Right (Z ** Refl)
locateSubsequenceRetention (KeepGenerationAction s ss t ts outside labelled rest) (S p) =
  case locateSubsequenceRetention rest p of
    Right (at ** exact) => Right (S at ** cong (map S) exact)
    Left absent => Left (refute rest p absent)
  where
    0 refute : (tail : GenerationActionSubsequence nameEq deletable _ _ ss ts) -> (wanted : Nat) ->
      ((n : Nat) -> Not (generationSubsequenceSourceOrdinal tail n = Just wanted)) ->
      (u : Nat) -> Not (generationSubsequenceSourceOrdinal (KeepGenerationAction s ss t ts outside labelled tail) u = Just (S wanted))
    refute tail wanted absent Z same = case same of Refl impossible
    refute tail wanted absent (S u) same =
      case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal tail u) (S wanted) same of
        (earlier ** (observed, eq)) => absent u (trans observed (cong Just (injective (sym eq))))
locateSubsequenceRetention (DeleteGenerationAction step tail omitted rest) Z =
  Left (\n, exact => case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal rest n) Z exact of
    (_ ** (_, equality)) => case equality of Refl impossible)
locateSubsequenceRetention (DeleteGenerationAction step tail omitted rest) (S p) =
  case locateSubsequenceRetention rest p of
    Right (at ** exact) => Right (at ** cong (map S) exact)
    Left absent => Left (\n, exact => case sourceSuccessorOrdinal (generationSubsequenceSourceOrdinal rest n) (S p) exact of
      (_ ** (observed, eq)) => absent n (trans observed (cong Just (injective (sym eq)))))
