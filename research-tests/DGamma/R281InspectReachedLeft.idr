module DGamma.R281InspectReachedLeft

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264ReadRegistrationHead
import DGamma.R264RegistrationRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R279BundleOrchestrationCell
import DGamma.R279CoreOrchestrationCell
import DGamma.R281ReadReachedControl
import DGamma.R281ReachedLeftRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| The original row fixes the requested action and expected parent role.
||| Read the checked reached row anew. A source root's ordered history is
||| not a claim about a reached roster, forcing reason, or placement.
public export
0 r281InspectReachedLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {leftOwner : name} ->
  {first, originalLast, reachedLast, l0, l1 : SystemState name key value world error} ->
  {source : Transitions first originalLast} -> {reached : Transitions first reachedLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  R279BodyOrchestrationAt leftBlock leftCell ->
  AlignedTransitions name key world error value nameEq keyEq reached ->
  (hit : LocatedActionOccurrence (transitionAction leftCell) reached) ->
  Either (R281ReachedLeftRefusal nameEq keyEq (locatedTransition hit))
    (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
      parent : Parent name ** R264ControlRow nameEq keyEq parent controlled control (locatedTransition hit))
r281InspectReachedLeft {name} {key} {world} {error} {value} nameEq keyEq original aligned hit =
  case orchestrationOrigin original of
    Left (_, R279CoreChildBirth child component row) =>
      birth child (ChildOf leftOwner) component (registrationRequest row)
    Right (_, R279BundleRootBirth _ root component row _) =>
      birth root Root component (registrationRequest row)
    Left (_, R279CoreChildControl child control row) =>
      controlAt child (ChildOf leftOwner) control (controlRequest row)
    Right (_, R279BundleRootControl _ root control _ row) =>
      controlAt root Root control (controlRequest row)
  where
    0 Verdict : Type
    Verdict = Either (R281ReachedLeftRefusal nameEq keyEq (locatedTransition hit))
      (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
        parent : Parent name ** R264ControlRow nameEq keyEq parent controlled control (locatedTransition hit))

    0 birth : (registered : name) -> (parent : Parent name) -> (component : Component key value world error) ->
      transitionAction leftCell = OInsert registered parent component -> Verdict
    birth registered parent component request = Left (R281ReachedLeftBirth registered parent component
      (r264ReadRegistrationHead nameEq keyEq registered parent component (locatedTransition hit) (afterActionOccurrence hit)
        (snd (alignedAppendSplit (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
          (replace {p = AlignedTransitions name key world error value nameEq keyEq}
            (sym (actionOccurrenceDecomposition hit)) aligned))) (trans (locatedAction hit) request)))

    0 controlAt : (controlled : name) -> (expected : Parent name) ->
      {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
      transitionAction leftCell = action -> Verdict
    controlAt controlled expected {action} control request =
      case r281ReadReachedControl nameEq keyEq aligned controlled expected control
        (MkLocatedActionOccurrence (actionBeforeState hit) (actionAfterState hit) (beforeActionOccurrence hit)
          (locatedTransition hit) (afterActionOccurrence hit) (trans (locatedAction hit) request) (actionOccurrenceDecomposition hit)) of
            Left (actual ** (found, other)) => Left (R281ReachedLeftWrongParent controlled control expected
              (trans (locatedAction hit) request) actual found other)
            Right row => Right (controlled ** action ** control ** expected ** row)
