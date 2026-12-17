module DGamma.R287ClassifyOpeningControl

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R279BundleOrchestrationCell
import DGamma.R279CoreOrchestrationCell
import DGamma.R285OriginalRoleHit
import DGamma.R287ControlAtOpeningContact
import DGamma.R287RoleControlAt

%default total
%unbound_implicits off

||| Keep real left births as births. For either native control of an
||| owned child or attached root, the authentic opening contact forces
||| its fixed controlled name to differ from the selected right actor.
public export
0 r287ClassifyOpeningControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock rightBlock) ->
  Either (registered : name ** parent : Parent name ** component : Component key value world error **
    R264RegistrationRow nameEq keyEq registered parent component leftCell)
    (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
      expected : Parent name ** row : R264ControlRow nameEq keyEq expected controlled control leftCell **
      (R287RoleControlAt (orchestrationOrigin role) expected control row, Not (controlled = rightOwner)))
r287ClassifyOpeningControl {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftOwner} {rightOwner} {source} {leftCell}
    aligned role rightBlock contact = read (orchestrationOrigin role) Refl
  where
    0 Verdict : Type
    Verdict = Either (registered : name ** parent : Parent name ** component : Component key value world error **
        R264RegistrationRow nameEq keyEq registered parent component leftCell)
      (controlled : name ** action : Action name key value world error ** control : O19LocalControl controlled action **
       expected : Parent name ** row : R264ControlRow nameEq keyEq expected controlled control leftCell **
       (R287RoleControlAt (orchestrationOrigin role) expected control row, Not (controlled = rightOwner)))

    0 foreignAt : {action : Action name key value world error} -> {controlled : name} -> {expected : Parent name} ->
      (control : O19LocalControl controlled action) ->
      R264ControlRow nameEq keyEq expected controlled control leftCell -> Not (controlled = rightOwner)
    foreignAt control row = r287ControlAtOpeningContact nameEq keyEq aligned control
      (MkLocatedActionOccurrence _ _ (beforeActionOccurrence hit) (locatedTransition hit) (afterActionOccurrence hit)
        (trans (locatedAction hit) (controlRequest row)) (actionOccurrenceDecomposition hit)) rightBlock contact
      where
        0 hit : LocatedActionOccurrence (transitionAction leftCell) source
        hit = r285OriginalRoleHit role

    0 read : (observed : Either (OccursIn leftCell (originalCore role), R279CoreOrchestrationCell nameEq keyEq leftOwner leftCell)
      (OccursIn leftCell (originalBundle role), R279BundleOrchestrationCell nameEq keyEq leftOwner (originalCore role) leftCell)) ->
      (0 exact : orchestrationOrigin role = observed) -> Verdict
    read (Left (_, R279CoreChildBirth child component row)) _ = Left (child ** ChildOf leftOwner ** component ** row)
    read (Right (_, R279BundleRootBirth _ root component row _)) _ = Left (root ** Root ** component ** row)
    read (Left (member, R279CoreChildControl child {action} control row)) exact =
      Right (child ** action ** control ** ChildOf leftOwner ** row **
        (replace {p = \origin => R287RoleControlAt origin (ChildOf leftOwner) control row}
          (sym exact) (R287CoreControlAt control member row), foreignAt control row))
    read (Right (member, R279BundleRootControl prior root {action} control earlier row)) exact =
      Right (root ** action ** control ** Root ** row **
        (replace {p = \origin => R287RoleControlAt origin Root control row}
          (sym exact) (R287AttachedControlAt control member prior earlier row), foreignAt control row))
