module DGamma.R240FinishAtReturnedCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R230SerialRootBegin
import DGamma.R230EmptyNeighborFinish
import DGamma.R222SerialCheckedReplay
import DGamma.R237AlignedTapeIdentity
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Promote the actually moved Begin to part of the prefix. The next pair
||| is the returned moved root followed by the head of its sealed suffix.
export
0 r240SecondDecomposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  {original : Transitions initial final} ->
  (front : Transitions initial first) -> {left : Transition first middle} -> {right : Transition middle last} ->
  {later : Transitions last final} -> {wanted : Action name key value world error} ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq original front left right later diamond) ->
  (view : R240SuffixHead (replayedSuffix result) wanted) ->
  appendTransitions (appendTransitions front (MoreTransitions (movedRight diamond) NoTransitions))
    (MoreTransitions (movedLeft diamond) (MoreTransitions (suffixHead view) (suffixRest view))) = swappedTrace result
r240SecondDecomposition front diamond result view =
  trans (appendTransitionsAssociative front (MoreTransitions (movedRight diamond) NoTransitions)
    (MoreTransitions (movedLeft diamond) (MoreTransitions (suffixHead view) (suffixRest view))))
    (trans (cong (\remaining => appendTransitions front
      (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) remaining))) (suffixSplit view))
      (sym (swappedDecomposition result)))
