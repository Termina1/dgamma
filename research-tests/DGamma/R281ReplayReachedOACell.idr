module DGamma.R281ReplayReachedOACell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R267MappedCell
import DGamma.R280LeftNextCell
import DGamma.R281CarrySealedCursor
import DGamma.R281InspectReachedActivation
import DGamma.R281InspectReachedLeft
import DGamma.R281MeasureReachedContact
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret one requested pair on the already reached tape. Only actual
||| directed contact, a checked Retire/Remove at the reached left cut,
||| owned reached activation, and a distinct controlled name license O/A.
||| No branch here assembles a reached block or reuses source forcing.
public export
0 r281ReplayReachedOACell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {leftCell : Transition l0 l1} -> {rightCell : Transition r0 r1} ->
  {leftMember : OccursIn leftCell (blockBody leftBlock)} ->
  {rightMember : OccursIn rightCell (actorBlockTrace rightBlock)} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (route : R280LeftNextCell leftBlock rightBlock leftCell rightCell leftMember rightMember) ->
  (images : R281ReachedNextCells prior route) ->
  Either
    (R281ReachedOARefusal nameEq keyEq (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner)
    (R281ReachedOASuccess prior (mappedHit (reachedLeft images)) (mappedHit (reachedRight images)) rightOwner)
r281ReplayReachedOACell {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {rightOwner}
    prior route images =
  case r281MeasureReachedContact leftHit rightHit of
    Left noncontact => Left (Left noncontact)
    Right (same ** (width, frame)) =>
      case r281InspectReachedActivation nameEq rightOwner (locatedTransition rightHit) of
        Left noActivation => Left (Right (Left noActivation))
        Right (activation, owns) =>
          case r281InspectReachedLeft nameEq keyEq (originalLeftRole route) (replayAligned (cursorBundle prior)) leftHit of
            Left noControl => Left (Right (Right (Left noControl)))
            Right (controlled ** action ** control ** parent ** row) =>
              case decEq @{nameEq} controlled (transitionActor (locatedTransition rightHit)) of
                Yes alias => Left (Right (Right (Right (controlled ** action ** control ** parent ** (row, alias)))))
                No apart => case alignRight same (locatedTransition rightHit) activation apart of
                  (paper, foreign) => case o19ControlActivationReplay nameEq keyEq protocol (cursorTrace prior)
                    (beforeActionOccurrence leftHit) (locatedTransition leftHit)
                    (replace {p = \at => Transition at (actionAfterState rightHit)} (sym same) (locatedTransition rightHit))
                    (afterActionOccurrence rightHit) frame (cursorBundle prior) control (controlRequest row) paper foreign of
                      (fiber ** (diamond ** (node, found, movedFound))) =>
                        case r281CarrySealedCursor prior (beforeActionOccurrence leftHit) (locatedTransition leftHit)
                          (replace {p = \at => Transition at (actionAfterState rightHit)} (sym same) (locatedTransition rightHit))
                          (afterActionOccurrence rightHit) diamond node of
                            (next ** (exact, step)) => Right (MkR281ReachedOASuccess same width frame controlled action
                              control parent row activation owns apart fiber diamond node found movedFound next exact step)
  where
    0 leftHit : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)
    leftHit = mappedHit (reachedLeft images)

    0 rightHit : LocatedActionOccurrence (transitionAction rightCell) (cursorTrace prior)
    rightHit = mappedHit (reachedRight images)

    0 alignRight : {a, b, d : SystemState name key value world error} ->
      (same : a = b) -> (right : Transition b d) -> {controlled : name} ->
      PaperActivationStep right -> Not (controlled = transitionActor right) ->
      (PaperActivationStep (replace {p = \at => Transition at d} (sym same) right),
       Not (controlled = transitionActor (replace {p = \at => Transition at d} (sym same) right)))
    alignRight Refl _ paper apart = (paper, apart)
