module DGamma.R240SealedHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R236NativeTape
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The first physical edge of a known nonempty returned suffix, keeping
||| the exact rest and dependent split. The action alone does not give a tag.
public export
record R240SuffixHead
  {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (suffix : Transitions first last) (action : Action name key value world error) where
  constructor MkR240SuffixHead
  suffixNext : SystemState name key value world error
  suffixHead : Transition first suffixNext
  suffixRest : Transitions suffixNext last
  0 suffixSplit : MoreTransitions suffixHead suffixRest = suffix
  0 suffixAction : transitionAction suffixHead = action

||| Use the public sealed action-word readback, not the hidden spine
||| constructors, to identify the head of the actual returned suffix.
export
0 r240SealedHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {from, middle, last, reachedFirst, reachedLast : SystemState name key value world error} ->
  (old : Transition from middle) -> (rest : Transitions middle last) ->
  (reached : Transitions reachedFirst reachedLast) ->
  SealedSuffixReplaySpine name key world error value nameEq keyEq (MoreTransitions old rest) reached ->
  R240SuffixHead reached (transitionAction old)
r240SealedHead nameEq keyEq old rest NoTransitions seal =
  case o19SealedActionWord nameEq keyEq seal of Refl impossible
r240SealedHead nameEq keyEq old rest (MoreTransitions {middle = next} edge remaining) seal =
  MkR240SuffixHead next edge remaining Refl (fst (consInjective (o19SealedActionWord nameEq keyEq seal)))

||| Read one actual rule tag at a physical ordinal, independently of labels.
export
0 r240TagAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Nat -> Transitions first last -> Maybe RuleTag
r240TagAt _ NoTransitions = Nothing
r240TagAt Z (MoreTransitions edge _) = Just (transitionTag edge)
r240TagAt (S i) (MoreTransitions _ rest) = r240TagAt i rest

||| A measured occurrence's exact decomposition pins the lookup to its tag.
export
0 r240LocatedTagAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {action : Action name key value world error} ->
  (tape : Transitions first last) -> (hit : LocatedActionOccurrence action tape) ->
  r240TagAt (locatedActionOrdinal hit) tape = Just (transitionTag (locatedTransition hit))
r240LocatedTagAt {name} {key} {world} {error} {value} tape (MkLocatedActionOccurrence _ _ front edge rest _ split) =
  trans (cong (r240TagAt (transitionCount front)) (sym split)) (underPrefix front edge rest)
  where
    0 underPrefix : {fst, before, afterState, end : SystemState name key value world error} ->
      (earlier : Transitions fst before) -> (selected : Transition before afterState) -> (later : Transitions afterState end) ->
      r240TagAt (transitionCount earlier) (appendTransitions earlier (MoreTransitions selected later)) = Just (transitionTag selected)
    underPrefix NoTransitions selected later = Refl
    underPrefix (MoreTransitions head tail) selected later = underPrefix tail selected later

||| Same coordinate on the same tape gives the same tag, even with repeated
||| action names and LAdvance's multiple rules.
export
0 r240SameOrdinalTag :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {la, ra : Action name key value world error} ->
  (tape : Transitions first last) -> (left : LocatedActionOccurrence la tape) -> (right : LocatedActionOccurrence ra tape) ->
  locatedActionOrdinal left = locatedActionOrdinal right ->
  transitionTag (locatedTransition left) = transitionTag (locatedTransition right)
r240SameOrdinalTag tape left right index = justInjective
  (trans (sym (r240LocatedTagAt tape left))
    (trans (cong (\position => r240TagAt position tape) index) (r240LocatedTagAt tape right)))

||| The authentic global ordinal relation fixes every occurrence beyond
||| the swapped pair. The moved cases cannot satisfy the suffix bound.
export
0 r240SuffixOrdinalUnmoved :
  {cut, target, source : Nat} ->
  LTE (S (S cut)) target -> AdjacentSwapOrdinalRelation cut target source -> source = target
r240SuffixOrdinalUnmoved _ (AdjacentPrefixOrdinal _) = Refl
r240SuffixOrdinalUnmoved after AdjacentMovedRightOrdinal = void (adjacentMovedRightNotSuffix after)
r240SuffixOrdinalUnmoved after AdjacentMovedLeftOrdinal = void (adjacentMovedLeftNotSuffix after)
r240SuffixOrdinalUnmoved _ (AdjacentSuffixOrdinal _) = Refl

||| Identify the tag of the actual sealed suffix head via the producer's
||| global occurrence map. Its origin is at this exact old ordinal, not
||| any other occurrence with the same LAdvance payload.
export
0 r240SealedHeadTag :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, first, middle, last, oldNext, final : SystemState name key value world error} ->
  (original : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (old : Transition last oldNext) -> (oldRest : Transitions oldNext final) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq original front left right (MoreTransitions old oldRest) diamond) ->
  (view : R240SuffixHead (replayedSuffix result) (transitionAction old)) ->
  transitionTag (suffixHead view) = transitionTag old
r240SealedHeadTag {name} {key} {world} {error} {value} {initial} {first} {last} {oldNext} {final}
  original front left right old oldRest diamond result view =
  trans (sym (replayActionTagPreserved (swappedOccurrenceCorrespondence result) reachedSite))
    (r240SameOrdinalTag original (replayActionOrigin (swappedOccurrenceCorrespondence result) reachedSite) sourceSite
      (trans (r240SuffixOrdinalUnmoved suffixBound (operationalOrdinalRelation (swappedOccurrenceFold result) reachedSite))
        (trans reachedCount (sym sourceCount))))
  where
    0 sourceSite : LocatedActionOccurrence (transitionAction old) original
    sourceSite = locatedFirstAfterPrefix original
      (appendTransitions front (MoreTransitions left (MoreTransitions right NoTransitions))) old oldRest
      (trans (appendTransitionsAssociative front (MoreTransitions left (MoreTransitions right NoTransitions)) (MoreTransitions old oldRest))
        (originalDecomposition result))

    0 reachedSite : LocatedActionOccurrence (transitionAction (suffixHead view)) (swappedTrace result)
    reachedSite = locatedFirstAfterPrefix (swappedTrace result)
      (appendTransitions front (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions)))
      (suffixHead view) (suffixRest view)
      (trans (appendTransitionsAssociative front
        (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions))
        (MoreTransitions (suffixHead view) (suffixRest view)))
        (trans (cong (\later => appendTransitions front (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) later))) (suffixSplit view))
          (sym (swappedDecomposition result))))

    0 sourceCount : locatedActionOrdinal sourceSite = transitionCount front + 2
    sourceCount = r236NativeAppendCount front (MoreTransitions left (MoreTransitions right NoTransitions))

    0 reachedCount : locatedActionOrdinal reachedSite = transitionCount front + 2
    reachedCount = r236NativeAppendCount front (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions))

    0 countTwo : (count : Nat) -> count + 2 = S (S count)
    countTwo Z = Refl
    countTwo (S count) = cong S (countTwo count)

    0 selfLTE : (count : Nat) -> LTE count count
    selfLTE Z = LTEZero
    selfLTE (S count) = LTESucc (selfLTE count)

    0 suffixBound : LTE (S (S (transitionCount front))) (locatedActionOrdinal reachedSite)
    suffixBound = replace {p = LTE (S (S (transitionCount front)))}
      (sym (trans reachedCount (countTwo (transitionCount front)))) (selfLTE (S (S (transitionCount front))))
