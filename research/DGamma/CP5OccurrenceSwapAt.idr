module DGamma.CP5OccurrenceSwapAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5OccurrenceSwapCheck
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Actual adjacent occurrences at a requested physical ordinal. This is not
||| a search by owner or action (both may repeat within the same trace).
public export
record AdjacentOccurrences
  {name, key, world, error : Type} {value : key -> Type}
  {initial, finalState : SystemState name key value world error}
  (ordinal : Nat) (source : Transitions initial finalState) where
  constructor MkAdjacentOccurrences
  beforePair : SystemState name key value world error
  withinPair : SystemState name key value world error
  afterPair : SystemState name key value world error
  beforeOccurrences : Transitions initial beforePair
  leftOccurrence : Transition beforePair withinPair
  rightOccurrence : Transition withinPair afterPair
  afterOccurrences : Transitions afterPair finalState
  0 pairAtOrdinal : transitionCount beforeOccurrences = ordinal
  0 pairInSource : appendTransitions beforeOccurrences
    (MoreTransitions leftOccurrence (MoreTransitions rightOccurrence afterOccurrences)) = source

||| The list-level requested index is authenticated by the checked tape.
export
0 locateOccurrencePair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (ordinal : Nat) -> (source : Transitions initial finalState) ->
  LT (S ordinal) (transitionCount source) -> AdjacentOccurrences ordinal source
locateOccurrencePair ordinal NoTransitions LTEZero impossible
locateOccurrencePair Z (MoreTransitions left NoTransitions) (LTESucc impossibleBound) =
  case impossibleBound of _ impossible
locateOccurrencePair Z (MoreTransitions {middle = one} left (MoreTransitions {middle = two} right later)) _ =
  MkAdjacentOccurrences initial one two NoTransitions left right later Refl Refl
locateOccurrencePair (S ordinal) (MoreTransitions head rest) (LTESucc bound) =
  case locateOccurrencePair ordinal rest bound of
    MkAdjacentOccurrences first middle last earlier left right later count exact =>
      MkAdjacentOccurrences first middle last (MoreTransitions head earlier) left right later
        (cong S count) (cong (MoreTransitions head) exact)

||| Dispatch a scheduled crossing by physical ordinal, with the exact prefix
||| theorem attached even when a native guard blocks the proposed crossing.
export
0 checkNativeOccurrenceSwapAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (ordinal : Nat) -> LT (S ordinal) (transitionCount source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (pair : AdjacentOccurrences ordinal source **
    Either (OccurrenceSwapFailure nameEq keyEq (leftOccurrence pair) (rightOccurrence pair))
      (AdjacentSwapOrientationEvidence (leftOccurrence pair) (rightOccurrence pair),
       (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (leftOccurrence pair) (rightOccurrence pair) **
         AdjacentSwapResult name key world error value protocol nameEq keyEq source
           (beforeOccurrences pair) (leftOccurrence pair) (rightOccurrence pair) (afterOccurrences pair) diamond)))
checkNativeOccurrenceSwapAt nameEq keyEq protocol source ordinal bound bundle =
  checkAt (locateOccurrencePair ordinal source bound)
  where
    0 checkAt : (pair : AdjacentOccurrences ordinal source) ->
      (found : AdjacentOccurrences ordinal source **
        Either (OccurrenceSwapFailure nameEq keyEq (leftOccurrence found) (rightOccurrence found))
          (AdjacentSwapOrientationEvidence (leftOccurrence found) (rightOccurrence found),
           (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (leftOccurrence found) (rightOccurrence found) **
             AdjacentSwapResult name key world error value protocol nameEq keyEq source
               (beforeOccurrences found) (leftOccurrence found) (rightOccurrence found) (afterOccurrences found) diamond)))
    checkAt pair = (pair ** checkNativeOccurrenceSwap nameEq keyEq protocol source
      (beforeOccurrences pair) (leftOccurrence pair) (rightOccurrence pair) (afterOccurrences pair) (pairInSource pair) bundle)
