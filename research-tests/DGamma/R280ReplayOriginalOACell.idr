module DGamma.R280ReplayOriginalOACell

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
import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R280MeasureOriginalContact
import DGamma.R280ContactAdjacentTape

%default total
%unbound_implicits off

||| One deliberately local interpreter clause. Measure the actual original
||| contact and require a checked left control and genuine right activation.
||| Observe the foreign-owner guard before using the licensed O/A replay.
||| Non-contact, opposite orchestration, left birth, and alias are retained.
public export
0 r280ReplayOriginalOACell :
  {name, key, world, error, result : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {leftCell : Transition l0 l1} -> {rightCell : Transition r0 r1} ->
  {leftMember : OccursIn leftCell (blockBody leftBlock)} ->
  {rightMember : OccursIn rightCell (actorBlockTrace rightBlock)} ->
  (protocol : RegistrationProtocol key value world error) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (route : R280LeftNextCell leftBlock rightBlock leftCell rightCell leftMember rightMember) ->
  (accept : (contact : R280OriginalCellContact route) -> (same : l1 = r0) ->
    (controlled : name) -> {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
    (parent : Parent name) -> R264ControlRow nameEq keyEq parent controlled control leftCell ->
    (fiber : Fiber name key value world error) ->
    (diamond : LocalRelationalDiamond name key world error value nameEq keyEq leftCell (replace {p = \at => Transition at r1} (sym same) rightCell)) ->
    AdjacentSwapResult name key world error value protocol nameEq keyEq source
      (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route))) leftCell (replace {p = \at => Transition at r1} (sym same) rightCell) (appendTransitions (fst (snd (rightNativeCut route))) (traceAfterBlock rightBlock)) diamond ->
    lookupFiber @{nameEq} controlled (registry l0) = Just fiber ->
    lookupFiber @{nameEq} controlled (registry (swappedMiddle diamond)) = Just fiber -> result) ->
  Either
    (Either (Not (S (transitionCount (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route)))) = transitionCount (appendTransitions (traceBeforeBlock rightBlock) (fst (rightNativeCut route)))))
      (Either (R279BodyOrchestrationAt rightBlock rightCell)
        (Either
          (registered : name ** parent : Parent name ** component : Component key value world error ** R264RegistrationRow nameEq keyEq registered parent component leftCell)
          (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action ** parent : Parent name **
          (R264ControlRow nameEq keyEq parent controlled control leftCell, controlled = transitionActor rightCell)))))
    result
r280ReplayOriginalOACell {name} {key} {world} {error} {value} {nameEq} {keyEq} {source} {leftBlock} {rightBlock} {leftCell} {rightCell} protocol bundle route accept =
  case r280MeasureOriginalContact route of
    Left nonContact => Left (Left nonContact)
    Right contact => case originalRightRole route of
      Left orchestration => Left (Right (Left orchestration))
      Right (activation, _) => case orchestrationOrigin (originalLeftRole route) of
        Left (_, R279CoreChildBirth child component row) => Left (Right (Right (Left (child ** ChildOf leftOwner ** component ** row))))
        Right (_, R279BundleRootBirth _ root component row _) => Left (Right (Right (Left (root ** Root ** component ** row))))
        Left (_, R279CoreChildControl child control row) =>
          controlAt contact activation child control (ChildOf leftOwner) row
        Right (_, R279BundleRootControl _ root control _ row) =>
          controlAt contact activation root control Root row
  where
    0 transportRight : {a, b : SystemState name key value world error} -> (same : a = b) -> (edge : Transition b r1) ->
      {controlled : name} -> PaperActivationStep edge -> Not (controlled = transitionActor edge) ->
      (PaperActivationStep (replace {p = \at => Transition at r1} (sym same) edge),
       Not (controlled = transitionActor (replace {p = \at => Transition at r1} (sym same) edge)))
    transportRight Refl _ paper apart = (paper, apart)

    0 controlAt : R280OriginalCellContact route -> PaperActivationStep rightCell ->
      (controlled : name) -> {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
      (parent : Parent name) -> R264ControlRow nameEq keyEq parent controlled control leftCell ->
      Either
        (Either (Not (S (transitionCount (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route)))) = transitionCount (appendTransitions (traceBeforeBlock rightBlock) (fst (rightNativeCut route)))))
          (Either (R279BodyOrchestrationAt rightBlock rightCell)
            (Either
              (registered : name ** parent : Parent name ** component : Component key value world error ** R264RegistrationRow nameEq keyEq registered parent component leftCell)
              (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action ** parent : Parent name **
          (R264ControlRow nameEq keyEq parent controlled control leftCell, controlled = transitionActor rightCell)))))
        result
    controlAt contact activation controlled {action} control parent row =
      case decEq @{nameEq} controlled (transitionActor rightCell) of
        Yes alias => Left (Right (Right (Right (controlled ** action ** control ** parent ** (row, alias)))))
        No apart => case r280ContactAdjacentTape route contact of
          (same ** tape) => case transportRight same rightCell activation apart of
            (paper, foreign) => case o19ControlActivationReplay nameEq keyEq protocol source
              (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route))) leftCell (replace {p = \at => Transition at r1} (sym same) rightCell) (appendTransitions (fst (snd (rightNativeCut route))) (traceAfterBlock rightBlock))
              tape bundle control (controlRequest row) paper foreign of
                (fiber ** (diamond ** (node, found, movedFound))) =>
                  Right (accept contact same controlled control parent row fiber diamond node found movedFound)
