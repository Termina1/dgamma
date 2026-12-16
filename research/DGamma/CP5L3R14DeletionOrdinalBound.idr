module DGamma.CP5L3R14DeletionOrdinalBound

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.Metatheory
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A verified deletion embedding never sends a survivor to an earlier
||| source coordinate. The proof uses all three native subsequences and
||| their actual offsets, not any projected trace or root selection.
public export
0 l3r14DeletionOrdinalBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  {selected : name} -> {episode : LocatedClosedEpisode name key world error value nameEq keyEq selected trace} ->
  {registered : List (RegistrationGeneration name)} -> {episodeStartOrdinal : Nat} ->
  {episodeStartLive : GenerationEnvironment name} ->
  (result : DeletionResult name key world error value nameEq keyEq trace selected episode registered episodeStartOrdinal episodeStartLive) ->
  {survivor, source : Nat} -> DeletionSurvivingOrdinalEmbedding result survivor source -> LTE survivor source
l3r14DeletionOrdinalBound result embedding = finish embedding
  where
    0 count : {first, end, targetFirst, targetEnd : SystemState name key value world error} ->
      {input : Transitions first end} -> {output : Transitions targetFirst targetEnd} ->
      {ordinal : Nat} -> {live : GenerationEnvironment name} ->
      {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
      GenerationActionSubsequence nameEq deletable ordinal live input output ->
      LTE (transitionCount output) (transitionCount input)
    count GenerationActionSubsequenceEnd = LTEZero
    count (KeepGenerationAction _ _ _ _ _ _ later) = LTESucc (count later)
    count (DeleteGenerationAction _ _ _ later) = lteSuccRight (count later)

    0 peel : (seen : Maybe Nat) -> {source : Nat} -> map S seen = Just source ->
      (earlier : Nat ** (seen = Just earlier, source = S earlier))
    peel Nothing Refl impossible
    peel (Just m) exact = (m ** (Refl, sym (justInjective exact)))

    0 position : {first, end, targetFirst, targetEnd : SystemState name key value world error} ->
      {input : Transitions first end} -> {output : Transitions targetFirst targetEnd} ->
      {ordinal : Nat} -> {live : GenerationEnvironment name} ->
      {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
      (filtering : GenerationActionSubsequence nameEq deletable ordinal live input output) ->
      (out, src : Nat) -> generationSubsequenceSourceOrdinal filtering out = Just src -> LTE out src
    position GenerationActionSubsequenceEnd out src exact = void (nothingIsNotJust exact)
    position (KeepGenerationAction _ _ _ _ _ _ later) Z src exact = LTEZero
    position (KeepGenerationAction _ _ _ _ _ _ later) (S out) src exact =
      case peel (generationSubsequenceSourceOrdinal later out) exact of
        (earlier ** (seen, shape)) => rewrite shape in LTESucc (position later out earlier seen)
    position (DeleteGenerationAction _ _ _ later) out src exact =
      case peel (generationSubsequenceSourceOrdinal later out) exact of
        (earlier ** (seen, shape)) => rewrite shape in lteSuccRight (position later out earlier seen)

    0 finish : {x, y : Nat} -> DeletionSurvivingOrdinalEmbedding result x y -> LTE x y
    finish (DeletionBeforeEmbedding {survivingOrdinal} {originalOrdinal} exact) =
      position (beforeDeletion result) survivingOrdinal originalOrdinal exact
    finish (DeletionEpisodeEmbedding {survivingOrdinal} {originalOrdinal} exact) =
      plusLteMonotone (count (beforeDeletion result))
        (position (episodeDeletion result) survivingOrdinal originalOrdinal exact)
    finish (DeletionAfterEmbedding {survivingOrdinal} {originalOrdinal} exact) =
      plusLteMonotone (plusLteMonotone (count (beforeDeletion result)) (count (episodeDeletion result)))
        (position (afterDeletion result) survivingOrdinal originalOrdinal exact)
