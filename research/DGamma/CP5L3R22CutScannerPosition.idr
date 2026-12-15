module DGamma.CP5L3R22CutScannerPosition

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22CutActivationLookup
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5O20ActivationPositionStepSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| The event position is the counter at the source cut, under the exact
||| surviving activation key. This is not the number of callback heads run.
public export
0 l3r22CutScannerPosition :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {event : RegistrationEvent name key world error value} ->
  (cut : L3R22RetainedCut nameEq whole event) ->
  eventChildPosition event = childrenBornInActivation @{nameEq} (survivingActivation (retainedAtCut cut))
    (indexedSurvivingChildCounts (birthIndex cut))
l3r22CutScannerPosition {nameEq} {event} cut =
  trans (cong eventChildPosition (indexedEvent cut))
    (o20EventActivationPositionKnown nameEq (birthOrdinal cut) (eventChild event) (eventParent event) (eventComponent event)
      (birthIndex cut) (survivingActivation (retainedAtCut cut)) (l3r22CutActivationLookup cut))
