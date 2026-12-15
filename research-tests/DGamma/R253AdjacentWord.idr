module DGamma.R253AdjacentWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R253WordCrossing
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Project a single native result using its own decomposition, checked
||| moved labels, and sealed suffix. No transition is reconstructed from a word.
public export
0 r253AdjacentWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {start, first, middle, last, end : SystemState name key value world error} ->
  {source : Transitions start end} -> {earlier : Transitions start first} ->
  {left : Transition first middle} -> {right : Transition middle last} -> {tail : Transitions last end} ->
  {diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right} ->
  (step : AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right tail diamond) ->
  (leftOK, rightOK : Action name key value world error -> Bool) ->
  leftOK (transitionAction left) = True -> rightOK (transitionAction right) = True ->
  R253WordCrossing leftOK rightOK (o19ActionWord source) (o19ActionWord (swappedTrace step))
r253AdjacentWord {name} {key} {world} {error} {value} {nameEq} {keyEq} {source} {earlier} {left} {right} {tail} {diamond}
    step leftOK rightOK approvedLeft approvedRight =
  replace {p = \after => R253WordCrossing leftOK rightOK (o19ActionWord source) after} (sym reachedWord)
    (replace {p = \before => R253WordCrossing leftOK rightOK before
      (o19ActionWord earlier ++ transitionAction right :: transitionAction left :: o19ActionWord tail)} (sym sourceWord)
      (prepend (o19ActionWord earlier) (R253CrossHere (transitionAction left) (transitionAction right)
        (o19ActionWord tail) approvedLeft approvedRight)))
  where
    0 prepend : {src, dst : List (Action name key value world error)} -> (leading : List (Action name key value world error)) ->
      R253WordCrossing leftOK rightOK src dst -> R253WordCrossing leftOK rightOK (leading ++ src) (leading ++ dst)
    prepend [] crosses = crosses
    prepend (head :: rest) crosses = R253CrossThere head (prepend rest crosses)

    0 sourceWord : o19ActionWord source = o19ActionWord earlier ++ transitionAction left :: transitionAction right :: o19ActionWord tail
    sourceWord = trans (cong o19ActionWord (sym (originalDecomposition step)))
      (o19ActionWordAppend earlier (MoreTransitions left (MoreTransitions right tail)))

    0 reachedWord : o19ActionWord (swappedTrace step) =
      o19ActionWord earlier ++ transitionAction right :: transitionAction left :: o19ActionWord tail
    reachedWord = trans (cong o19ActionWord (swappedDecomposition step))
      (trans (o19ActionWordAppend earlier (MoreTransitions (movedRight diamond)
        (MoreTransitions (movedLeft diamond) (replayedSuffix step))))
        (cong (o19ActionWord earlier ++) (cong2 (::) (movedRightAction diamond)
          (cong2 (::) (movedLeftAction diamond)
            (sealedSuffixActionFoldSame name key world error value nameEq keyEq (List (Action name key value world error))
              (::) [] (sealedSuffixReplay step))))))
