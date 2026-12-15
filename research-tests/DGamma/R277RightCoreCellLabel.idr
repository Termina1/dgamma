module DGamma.R277RightCoreCellLabel

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264CoreCell
import DGamma.R264RegistrationRow
import DGamma.R277RightCoreVeto
import DGamma.R277RightLifecycleLabel

%default total
%unbound_implicits off

||| Consume the role, check and lookup read on the exact native cell.
||| For Retire and Remove, decide the actual controlled name: it is either
||| independently distinct from the left actor or a veto with its own row.
public export
0 r277RightCoreCellLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) ->
  {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
  R264CoreCell nameEq keyEq right edge ->
  ((child : name) -> (component : Component key value world error) ->
    transitionAction edge = OInsert child (ChildOf right) component -> Not (child = left)) ->
  Either (R277RightCoreVeto nameEq keyEq left right edge)
    (O19ExpandedRightLabel left right (transitionAction edge) (transitionTag edge))
r277RightCoreCellLabel nameEq keyEq left right {edge} (R264CoreLife lifecycle _) fresh =
  case r277RightLifecycleLabel nameEq right edge of
    No notPaper => Left (R277RightLifecycleVeto lifecycle notPaper)
    Yes label => Right (ExpandedPaperLabel label)
r277RightCoreCellLabel nameEq keyEq left right {edge} (R264CoreChildRegistration child component row) fresh =
  Right (replace {p = O19ExpandedRightLabel left right (transitionAction edge)} (sym (registrationTag row))
    (replace {p = \action => O19ExpandedRightLabel left right action OInsertTag} (sym (registrationRequest row))
      (ExpandedChildLabel child component (fresh child component (registrationRequest row)))))
r277RightCoreCellLabel nameEq keyEq left right {edge} (R264CoreChildControl controlled control row) fresh =
  case decEq @{nameEq} controlled left of
    Yes alias => Left (R277RightControlVeto controlled control row alias)
    No distinct => Right
      (replace {p = \action => O19ExpandedRightLabel left right action (transitionTag edge)} (sym (controlRequest row))
        (ExpandedControlLabel controlled control distinct))
