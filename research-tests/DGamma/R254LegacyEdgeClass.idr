module DGamma.R254LegacyEdgeClass

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.Metatheory
import DGamma.R254OwnedOrYielded

%default total
%unbound_implicits off

||| Follow native transition membership through the genuine restricted body.
||| No action-list membership can identify which dependent edge was read.
public export
0 r254LegacyEdgeClass :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {start, end, before, afterState : SystemState name key value world error} ->
  {body : Transitions start end} -> LegacyActorOnly actor body ->
  (step : Transition before afterState) -> OccursIn step body -> R254OwnedOrYielded actor (transitionAction step)
r254LegacyEdgeClass LegacyActorEnd _ hit impossible
r254LegacyEdgeClass (LegacyActorStep step rest lifecycle owned tail) _ OccursHere =
  Left (lifecycle, trans (sym (o19TransitionActorOwner step)) owned)
r254LegacyEdgeClass (LegacyActorYield {child} {childComponent} step rest label tail) _ OccursHere =
  Right (child ** childComponent ** label)
r254LegacyEdgeClass (LegacyActorStep step rest lifecycle owned tail) chosen (OccursLater hit) =
  r254LegacyEdgeClass tail chosen hit
r254LegacyEdgeClass (LegacyActorYield step rest label tail) chosen (OccursLater hit) =
  r254LegacyEdgeClass tail chosen hit
