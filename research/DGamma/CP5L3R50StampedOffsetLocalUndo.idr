module DGamma.CP5L3R50StampedOffsetLocalUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R49NativeOriginObservations
import DGamma.CP5L3R50AnchorOutcome
import DGamma.CP5L3R50OffsetAnchors
import DGamma.CP5L3R50ProjectAlignedAnchorUndo
import DGamma.CP5L3R50StampedAnchorAgreement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At an exact stamped pair, bring both successful observations to their
||| own anchors using Definition 60. Compare the captured original inverses
||| by projecting through the common local result, not by sharing an actor.
public export
0 l3r50StampedOffsetLocalUndo :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {component : Component key value world error} ->
  {viewL, viewR : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {stampL, stampR : RegistrationGeneration name} ->
  (yieldedL : L3R48StampedYield nameEq keyEq leftActor tapeL component viewL step rest stampL) ->
  (yieldedR : L3R48StampedYield nameEq keyEq rightActor tapeR component viewR step rest stampR) ->
  L3R49NativeOriginObservations yieldedL -> L3R49NativeOriginObservations yieldedR ->
  TraceIndependent name key world error value keyEq tapeL ->
  TraceIndependent name key world error value keyEq tapeR ->
  L3R50OffsetAnchors yieldedL yieldedR ->
  (input : LocalState key value world (componentProvisions component)) ->
  LocalStateRuntimeRelated
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield yieldedL)))
      (normalizeLocal @{keyEq} (componentProvisions component) input))
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield yieldedR)))
      (normalizeLocal @{keyEq} (componentProvisions component) input))
l3r50StampedOffsetLocalUndo {nameEq} {keyEq} {leftActor} {rightActor} {component} {viewL} {viewR} {step} {rest}
    yieldedL yieldedR observationsL observationsR independenceL independenceR
    (MkL3R50OffsetAnchors anchorL anchorR pathL pathR capabilitySame inputSame) =
  l3r50ProjectAlignedAnchorUndo nameEq keyEq leftActor rightActor component viewL viewR step rest anchorL anchorR
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield yieldedL))))
    (stageInverse (nativeEvaluation (atYieldNative (stampedYield yieldedR))))
    capabilitySame inputSame
    (l3r50StampedAnchorAgreement yieldedL observationsL independenceL anchorL pathL)
    (l3r50StampedAnchorAgreement yieldedR observationsR independenceR anchorR pathR)
