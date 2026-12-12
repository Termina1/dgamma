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

||| Same-dictionary identity of the actual checked Begin observation and
||| the checked early Begin. Project only the endpoint used to license Finish.
export
0 r240AlignedBeginCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {before, actualEnd, knownEnd : SystemState name key value world error} ->
  (actual : Transition before actualEnd) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions actual NoTransitions) ->
  transitionAction actual = LBegin actor -> BeginStep nameEq keyEq actor before knownEnd -> actualEnd = knownEnd
r240AlignedBeginCut nameEq keyEq actor {before} {actualEnd} _
    (AlignedStep action tag checked NoTransitions AlignedEnd) sameAction opening =
  cong DPair.fst (r237AlignedHeadIdentity nameEq keyEq (LBegin actor)
    (replace {p = \request => checkedApplyAction @{nameEq} @{keyEq} request before = Just (tag, actualEnd)} sameAction checked)
    (beginEquation opening))

||| Finish the original observed empty program before the moved root. The
||| starting endpoint is the actual moved Begin of the first O/A node.
export
0 r240FinishBeforeMovedRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))) ->
  componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = [] ->
  (finished : SystemState name key value world error **
    checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) (swappedMiddle diamond) = Just (LFinishTag, finished))
r240FinishBeforeMovedRoot {name} {key} {world} {error} {value} nameEq keyEq owner actor root component input diamond empty =
  transportFinish
    (r240AlignedBeginCut nameEq keyEq actor (movedRight diamond)
      (fst (alignedAppendSplit (MoreTransitions (movedRight diamond) NoTransitions)
        (MoreTransitions (movedLeft diamond) NoTransitions) (movedPairAligned diamond)))
      (movedRightAction diamond)
      (crossingEarlyOpening (r239OriginalBeginView nameEq keyEq owner actor root component input)))
    (completedFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))
  where
    0 transportFinish : {beginCut, finishCut : SystemState name key value world error} ->
      swappedMiddle diamond = beginCut ->
      checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) beginCut = Just (LFinishTag, finishCut) ->
      (finished : SystemState name key value world error **
        checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) (swappedMiddle diamond) = Just (LFinishTag, finished))
    transportFinish {finishCut} exact equation = (finishCut **
      replace {p = \cut => checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) cut = Just (LFinishTag, finishCut)}
        (sym exact) equation)

||| The first moved edge is checked on the actual moved-pair alignment;
||| its target WF is the second swap's source invariant.
export
0 r240MovedBeginValid :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, middle, last : SystemState name key value world error} ->
  {left : Transition first middle} -> {right : Transition middle last} ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  registryWellFormed @{nameEq} @{keyEq} (swappedMiddle diamond) = True
r240MovedBeginValid nameEq keyEq diamond =
  nonemptyAlignedCutValid nameEq keyEq (movedRight diamond) NoTransitions
    (fst (alignedAppendSplit (MoreTransitions (movedRight diamond) NoTransitions)
      (MoreTransitions (movedLeft diamond) NoTransitions) (movedPairAligned diamond)))
