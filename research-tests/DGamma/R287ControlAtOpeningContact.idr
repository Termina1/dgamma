module DGamma.R287ControlAtOpeningContact

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247LocatedCheckedEquation
import DGamma.R247ReadControlPhase
import DGamma.R264ControlRow
import DGamma.R265ControlPresent
import DGamma.R281MeasureReachedContact
import DGamma.R286OriginalBegin
import DGamma.R287ControlBeforeBegin

%default total
%unbound_implicits off

||| Native Retire/Remove at the actual source hit, followed by the
||| selected block's checked Begin at measured original contact. Read the
||| native row there; neither endpoint is assumed from a separate cut.
public export
0 r287ControlAtOpeningContact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {controlled, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
  (hit : LocatedActionOccurrence action source) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  S (locatedActionOrdinal hit) = transitionCount (traceBeforeBlock rightBlock) -> Not (controlled = rightOwner)
r287ControlAtOpeningContact {name} {key} {world} {error} {value}
    nameEq keyEq {controlled} {rightOwner} aligned control hit rightBlock contact alias =
  case r281MeasureReachedContact hit (r286OriginalBegin rightBlock) of
    Left apart => apart contact
    Right (joint ** _) => case r265ControlPresent nameEq keyEq controlled control
        (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit))
        (r247LocatedCheckedEquation nameEq keyEq aligned hit) of
      (fiber ** found) => r287ControlBeforeBegin nameEq keyEq control
        (MkR264ControlRow {parent = fiberParent fiber} fiber found Refl (locatedAction hit)
          (r247LocatedCheckedEquation nameEq keyEq aligned hit)
          (r247ReadControlPhase nameEq keyEq aligned controlled control hit fiber found))
        (replace {p = \cut => BeginStep nameEq keyEq rightOwner cut (blockStart rightBlock)} (sym joint) (blockOpening rightBlock)) alias
