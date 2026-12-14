module DGamma.R247BilateralControlPhases

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R246ControlBirthReadback
import DGamma.R247ControlPhase
import DGamma.R247ReadControlPhase
import Decidable.Equality

%default total
%unbound_implicits off

||| Classify both native cuts independently, using R246's authenticated
||| rows. Immutable metadata and a bilateral generation map do not imply
||| matching mutable phases; each phase is proved from its own rule.
public export
0 r247BilateralControlPhases :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (map : ActionRegistrationReplayCorrespondence name key world error value source target) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  AlignedTransitions name key world error value nameEq keyEq target ->
  (controlled : name) -> {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
  (hit : LocatedActionOccurrence action target) ->
  (readback : R246ControlBirthReadback name key world error value nameEq map controlled hit) ->
  (R247ControlPhase nameEq control (actionBeforeState (replayActionOrigin map hit)) (actionAfterState (replayActionOrigin map hit))
    (transitionTag (locatedTransition (replayActionOrigin map hit))) (controlOldRow readback),
   R247ControlPhase nameEq control (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit)) (controlNewRow readback))
r247BilateralControlPhases nameEq keyEq map oldAligned newAligned controlled control hit readback =
  (r247ReadControlPhase nameEq keyEq oldAligned controlled control (replayActionOrigin map hit) (controlOldRow readback) (controlOldFound readback),
   r247ReadControlPhase nameEq keyEq newAligned controlled control hit (controlNewRow readback) (controlNewFound readback))
