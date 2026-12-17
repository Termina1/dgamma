module DGamma.R285ReplayPhysicalOA

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R281InspectReachedActivation
import DGamma.R281InspectReachedLeft
import DGamma.R281MeasureReachedContact
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R284CertifySealedOA
import Decidable.Equality

%default total
%unbound_implicits off

||| Native guard core for a physically selected pair. No original right
||| candidate is mapped. The caller selects/authenticates the occurrences;
||| this core checks actual contact, rule/actor, control/parent and alias.
public export
0 r285ReplayPhysicalOA :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  {rightRequest : Action name key value world error} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (rightOwner : name) ->
  (leftHit : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
  (rightHit : LocatedActionOccurrence rightRequest (cursorTrace prior)) ->
  Either (R281ReachedOARefusal nameEq keyEq leftHit rightHit rightOwner)
         (R284CertifiedOA prior leftHit rightHit rightOwner)
r285ReplayPhysicalOA {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    prior role rightOwner leftHit rightHit =
  case r281MeasureReachedContact leftHit rightHit of
    Left noncontact => Left (Left noncontact)
    Right (same ** (width, frame)) =>
      case r281InspectReachedActivation nameEq rightOwner (locatedTransition rightHit) of
        Left noActivation => Left (Right (Left noActivation))
        Right (activation, owns) =>
          case r281InspectReachedLeft nameEq keyEq role (replayAligned (cursorBundle prior)) leftHit of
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
                        Right (r284CertifySealedOA prior leftHit rightHit same width frame controlled action
                          control parent row activation owns apart fiber diamond node found movedFound)
  where
    0 alignRight : {a, b, d : SystemState name key value world error} ->
      (same : a = b) -> (right : Transition b d) -> {controlled : name} ->
      PaperActivationStep right -> Not (controlled = transitionActor right) ->
      (PaperActivationStep (replace {p = \at => Transition at d} (sym same) right),
       Not (controlled = transitionActor (replace {p = \at => Transition at d} (sym same) right)))
    alignRight Refl _ paper apart = (paper, apart)
