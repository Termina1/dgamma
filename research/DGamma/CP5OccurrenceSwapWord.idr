module DGamma.CP5OccurrenceSwapWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5OccurrenceSwapAt
import DGamma.CP5OccurrenceSwapRoute
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Pure physical transposition of two adjacent items. No-op out of bounds;
||| native replay only uses the certified in-bounds case.
public export
swapAdjacentAt : {item : Type} -> Nat -> List item -> List item
swapAdjacentAt Z (left :: right :: later) = right :: left :: later
swapAdjacentAt (S ordinal) (head :: tail) = head :: swapAdjacentAt ordinal tail
swapAdjacentAt _ word = word

private
0 swapAdjacentAfter : {item : Type} -> (earlier : List item) -> (left, right : item) -> (later : List item) ->
  swapAdjacentAt (length earlier) (earlier ++ left :: right :: later) = earlier ++ right :: left :: later
swapAdjacentAfter [] left right later = Refl
swapAdjacentAfter (head :: tail) left right later = cong (head ::) (swapAdjacentAfter tail left right later)

||| The list-level occurrence IDs and their projected action values can use
||| the exact same ordinal route even when several occurrences share a label.
export
0 swapAdjacentMaps : {source, target : Type} -> (f : source -> target) -> (ordinal : Nat) -> (word : List source) ->
  map f (swapAdjacentAt ordinal word) = swapAdjacentAt ordinal (map f word)
swapAdjacentMaps f Z [] = Refl
swapAdjacentMaps f Z [head] = Refl
swapAdjacentMaps f Z (left :: right :: later) = Refl
swapAdjacentMaps f (S ordinal) [] = Refl
swapAdjacentMaps f (S ordinal) (head :: tail) = cong (f head ::) (swapAdjacentMaps f ordinal tail)

||| The complete reached action word is the requested list transposition.
||| This bridges a priority route over projections to native replay without
||| comparing repeated actions or constructing a new executable suffix.
export
0 occurrenceResultWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} -> {source : Transitions initial finalState} ->
  {ordinal : Nat} -> (pair : AdjacentOccurrences ordinal source) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (leftOccurrence pair) (rightOccurrence pair)) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq source
    (beforeOccurrences pair) (leftOccurrence pair) (rightOccurrence pair) (afterOccurrences pair) diamond) ->
  o19ActionWord (swappedTrace result) = swapAdjacentAt ordinal (o19ActionWord source)
occurrenceResultWord {name} {key} {world} {error} {value} {nameEq} {keyEq} {source} {ordinal} pair diamond result =
  trans targetWord (trans (sym plannedSwap) (sym (cong (swapAdjacentAt ordinal) sourceWord)))
  where
    0 sourceWord : o19ActionWord source = o19ActionWord (beforeOccurrences pair) ++
      transitionAction (leftOccurrence pair) :: transitionAction (rightOccurrence pair) :: o19ActionWord (afterOccurrences pair)
    sourceWord = trans (sym (cong o19ActionWord (pairInSource pair)))
      (o19ActionWordAppend (beforeOccurrences pair)
        (MoreTransitions (leftOccurrence pair) (MoreTransitions (rightOccurrence pair) (afterOccurrences pair))))

    0 plannedSwap : swapAdjacentAt ordinal (o19ActionWord (beforeOccurrences pair) ++
      transitionAction (leftOccurrence pair) :: transitionAction (rightOccurrence pair) :: o19ActionWord (afterOccurrences pair)) =
      o19ActionWord (beforeOccurrences pair) ++ transitionAction (rightOccurrence pair) ::
        transitionAction (leftOccurrence pair) :: o19ActionWord (afterOccurrences pair)
    plannedSwap = replace {p = \index => swapAdjacentAt index (o19ActionWord (beforeOccurrences pair) ++
      transitionAction (leftOccurrence pair) :: transitionAction (rightOccurrence pair) :: o19ActionWord (afterOccurrences pair)) =
      o19ActionWord (beforeOccurrences pair) ++ transitionAction (rightOccurrence pair) ::
        transitionAction (leftOccurrence pair) :: o19ActionWord (afterOccurrences pair)}
      (trans (o19ActionWordLength (beforeOccurrences pair)) (pairAtOrdinal pair))
      (swapAdjacentAfter (o19ActionWord (beforeOccurrences pair)) (transitionAction (leftOccurrence pair))
        (transitionAction (rightOccurrence pair)) (o19ActionWord (afterOccurrences pair)))

    0 targetWord : o19ActionWord (swappedTrace result) = o19ActionWord (beforeOccurrences pair) ++
      transitionAction (rightOccurrence pair) :: transitionAction (leftOccurrence pair) :: o19ActionWord (afterOccurrences pair)
    targetWord = trans (cong o19ActionWord (swappedDecomposition result))
      (trans (o19ActionWordAppend (beforeOccurrences pair)
        (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) (replayedSuffix result))))
        (cong (o19ActionWord (beforeOccurrences pair) ++) (cong2 (::) (movedRightAction diamond)
          (cong2 (::) (movedLeftAction diamond)
            (sealedSuffixActionFoldSame name key world error value nameEq keyEq (List (Action name key value world error))
              (::) [] (sealedSuffixReplay result))))))

public export
applyOccurrenceOrdinals : {item : Type} -> List Nat -> List item -> List item
applyOccurrenceOrdinals [] word = word
applyOccurrenceOrdinals (ordinal :: later) word = applyOccurrenceOrdinals later (swapAdjacentAt ordinal word)

||| If a projected word consists of labels attached to fixed occurrence IDs,
||| full index replay acts on those labels by exactly the same ID route.
export
0 occurrenceOrdinalsMap : {source, target : Type} -> (f : source -> target) -> (ordinals : List Nat) -> (word : List source) ->
  map f (applyOccurrenceOrdinals ordinals word) = applyOccurrenceOrdinals ordinals (map f word)
occurrenceOrdinalsMap f [] word = Refl
occurrenceOrdinalsMap f (ordinal :: later) word = trans (occurrenceOrdinalsMap f later (swapAdjacentAt ordinal word))
  (cong (applyOccurrenceOrdinals later) (swapAdjacentMaps f ordinal word))

||| Only a wholly successful route realizes its requested list order. A
||| blocked prefix remains available in the input certificate, but cannot
||| return an endpoint claiming the full projected word.
export
0 completedOccurrenceWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} -> {source : Transitions initial finalState} ->
  {ordinals : List Nat} -> CheckedOccurrenceRoute protocol nameEq keyEq source ordinals ->
  Maybe (reached : SystemState name key value world error ** target : Transitions initial reached **
    (ReplayInvariantBundle name key world error value protocol nameEq keyEq target,
     FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target,
     o19ActionWord target = applyOccurrenceOrdinals ordinals (o19ActionWord source)))
completedOccurrenceWord {finalState} {source} (OccurrenceRouteComplete bundle) =
  Just (finalState ** source ** (bundle, FiniteAdjacentSwapDone, Refl))
completedOccurrenceWord (OccurrenceRouteBlocked _ _) = Nothing
completedOccurrenceWord {source} (OccurrenceRoutePassed {remaining = ordinals} pair orientation diamond result remaining) =
  case completedOccurrenceWord remaining of
    Nothing => Nothing
    Just (reached ** target ** (bundle, derivation, word)) => Just (reached ** target **
      (bundle, FiniteAdjacentSwapStep source (beforeOccurrences pair) (leftOccurrence pair) (rightOccurrence pair)
        (afterOccurrences pair) orientation diamond result target derivation,
       trans word (cong (applyOccurrenceOrdinals ordinals) (occurrenceResultWord pair diamond result))))
