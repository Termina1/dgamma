module DGamma.R282ReplayOriginalThenRequests

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R280LeftNextCell

import DGamma.R280OriginalCellContact

import DGamma.Coeffects
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R267MappedCell
import DGamma.R281MapOriginalNextCells
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R281ReplayOriginalToCursor
import DGamma.R281ReplayReachedOACell

import DGamma.R281ReachedLeftRefusal
import DGamma.R259ReadActivation
import DGamma.R259ActivationKind
import DGamma.R282AfterSecond
import DGamma.R282OAExecution
import DGamma.R282OARequests
import DGamma.R282RunOARequests
import DGamma.R281ReplayOriginalThenNext

%default total
%unbound_implicits off

||| Use the literal R281 two-request entry. Its original refusals stay in
||| the outer result, and its own reached refusal reaches the consumer
||| unchanged. Only its actual second return starts the worklist.
public export
0 r282ReplayOriginalThenRequests :
  {name, key, world, error, result : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {leftCell : Transition l0 l1} -> {rightCell : Transition r0 r1} ->
  {leftMember : OccursIn leftCell (blockBody leftBlock)} ->
  {rightMember : OccursIn rightCell (actorBlockTrace rightBlock)} ->
  {nl0, nl1, nr0, nr1 : SystemState name key value world error} ->
  {nextLeft : Transition nl0 nl1} -> {nextRight : Transition nr0 nr1} ->
  {nextLeftMember : OccursIn nextLeft (blockBody leftBlock)} ->
  {nextRightMember : OccursIn nextRight (actorBlockTrace rightBlock)} ->
  (protocol : RegistrationProtocol key value world error) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (route : R280LeftNextCell leftBlock rightBlock leftCell rightCell leftMember rightMember) ->
  (request : R280LeftNextCell leftBlock rightBlock nextLeft nextRight nextLeftMember nextRightMember) ->
  {n : Nat} -> (more : R282OARequests leftBlock rightBlock n) ->
  (accept : (contact : R280OriginalCellContact route) -> (same : l1 = r0) ->
    (controlled : name) -> {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
    (parent : Parent name) -> R264ControlRow nameEq keyEq parent controlled control leftCell ->
    (fiber : Fiber name key value world error) ->
    (diamond : LocalRelationalDiamond name key world error value nameEq keyEq leftCell (replace {p = \at => Transition at r1} (sym same) rightCell)) ->
    (node : AdjacentSwapResult name key world error value protocol nameEq keyEq source
      (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route))) leftCell (replace {p = \at => Transition at r1} (sym same) rightCell) (appendTransitions (fst (snd (rightNativeCut route))) (traceAfterBlock rightBlock)) diamond) ->
    lookupFiber @{nameEq} controlled (registry l0) = Just fiber ->
    lookupFiber @{nameEq} controlled (registry (swappedMiddle diamond)) = Just fiber ->
    (next : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
    the (finish : SystemState name key value world error ** Transitions first finish)
      (cursorFinal next ** cursorTrace next) = (replayedFinal node ** swappedTrace node) ->
    NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (cursorTrace next) ->
    (images : R281ReachedNextCells next request) ->
    (observed : Either
      (R281ReachedOARefusal nameEq keyEq (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner)
      (R281ReachedOASuccess next (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner)) ->
    R282AfterSecond more observed -> result) ->
  Either
    (Either (Not (S (transitionCount (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route)))) = transitionCount (appendTransitions (traceBeforeBlock rightBlock) (fst (rightNativeCut route)))))
      (Either (R279BodyOrchestrationAt rightBlock rightCell)
        (Either
          (registered : name ** parent : Parent name ** component : Component key value world error ** R264RegistrationRow nameEq keyEq registered parent component leftCell)
          (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action ** parent : Parent name **
          (R264ControlRow nameEq keyEq parent controlled control leftCell, controlled = transitionActor rightCell)))))
    result
r282ReplayOriginalThenRequests protocol bundle unique route request more accept =
  r281ReplayOriginalThenNext protocol bundle unique route request
    (\contact, same, controlled, control, parent, row, fiber, diamond, node, found, movedFound, cursor, exact, step, images, observed =>
      accept contact same controlled control parent row fiber diamond node found movedFound cursor exact step images observed
        (case observed of
          Left _ => ()
          Right second => r282RunOARequests (nextCursor second) more))
