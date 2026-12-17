module DGamma.R242SegmentsAtNode

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R222SerialCheckedReplay
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R242Segments
import DGamma.R242SealTail
import Decidable.Equality

%default total
%unbound_implicits off

||| Take the unchanged opening edge, the next node's actual moved pair,
||| and the actual twice-replayed tail. The second seal's source is the
||| physical remainder of the first seal identified by the same view that
||| the second node used. No alignment, tape, or tail equality is guessed.
public export
0 r242SegmentsAtSecondNode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, cut, beginEnd, sourceHeadStart, sourceTailStart, originalEnd, returnStart, returnEnd : SystemState name key value world error} ->
  (front : Transitions initial cut) -> (opening : Transition cut beginEnd) ->
  (sourceHead : Transition sourceHeadStart sourceTailStart) -> (originalTail : Transitions sourceTailStart originalEnd) ->
  (firstSuffix : Transitions returnStart returnEnd) -> (view : R240SuffixHead firstSuffix (transitionAction sourceHead)) ->
  SealedSuffixReplaySpine name key world error value nameEq keyEq (MoreTransitions sourceHead originalTail) firstSuffix ->
  {current : Transitions initial returnEnd} -> (rootEdge : Transition beginEnd returnStart) ->
  (node : R240FinishSwap name key world error value protocol nameEq keyEq current
    (appendTransitions front (MoreTransitions opening NoTransitions)) rootEdge (suffixHead view) (suffixRest view)) ->
  (actor, root : name) -> (component : Component key value world error) ->
  transitionAction opening = LBegin actor -> transitionTag opening = LBeginTag ->
  transitionAction sourceHead = LAdvance actor -> transitionTag (suffixHead view) = LFinishTag ->
  transitionAction rootEdge = OInsert root Root component -> transitionTag rootEdge = OInsertTag ->
  R242ThreeSegments name key world error value nameEq keyEq front originalTail actor root component (swappedTrace (finishResult node))
r242SegmentsAtSecondNode {name} {key} {world} {error} {value} protocol nameEq keyEq
    {beginEnd} front opening sourceHead originalTail firstSuffix view firstSeal rootEdge
    (MkR240FinishSwap diamond result _) actor root component openAction openTag sourceAction finishTag rootAction rootTag =
  MkR242ThreeSegments beginEnd (swappedMiddle diamond) (swappedFinal diamond)
    opening (movedRight diamond) (movedLeft diamond) (replayedSuffix result)
    assembled
    (Builtin.snd (alignedAppendSplit front
      (MoreTransitions opening (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) (replayedSuffix result))))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym assembled) (replayAligned (swappedPremises result)))))
    openAction openTag
    (trans (movedRightAction diamond) (trans (suffixAction view) sourceAction)) (trans (movedRightTag diamond) finishTag)
    (trans (movedLeftAction diamond) rootAction) (trans (movedLeftTag diamond) rootTag)
    (r242OriginalTailWord nameEq keyEq sourceHead originalTail firstSuffix view (replayedSuffix result) firstSeal (sealedSuffixReplay result))
  where
    0 assembled : appendTransitions front
      (MoreTransitions opening (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) (replayedSuffix result)))) = swappedTrace result
    assembled = trans (sym (appendTransitionsAssociative front (MoreTransitions opening NoTransitions)
      (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) (replayedSuffix result)))))
      (sym (swappedDecomposition result))
