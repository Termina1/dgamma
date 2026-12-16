module DGamma.CP5L3R27RejectForwardRetainedPeer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R25RetainedChosenScopes
import DGamma.CP5L3R27RejectClosingAtResident
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the retained right row's backward scope, its actual R25 resident
||| left match, and the chosen inverse at the left closing row.
public export
0 l3r27RejectForwardRetainedPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) -> (actor : name) ->
  (eventR, eventL : RegistrationEvent name key world error value) ->
  Elem eventR (rightEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))) ->
  Elem eventL (leftEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))) ->
  lookupCurrentGeneration @{nameEq} (renameForward (chosen result) actor)
    (rightFinalGenerations (generatedRegistrationTree inputs)) = Just (eventChildGeneration eventR) ->
  renameBackward (currentNameBijection (endpointRenaming inputs)) (renameForward (chosen result) actor) = eventChild eventL ->
  L3R24ResidentPeer nameEq finalL (leftFinalIndex (generatedRegistrationTree inputs)) eventL ->
  Not (L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL actor)
l3r27RejectForwardRetainedPeer inputs result actor eventR eventL memberR memberL currentR fixedBack livingL row =
  l3r27RejectClosingAtResident (nativeLeft (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))))
    eventL memberL livingL (trans (sym (renameLeftInverse (chosen result) actor))
      (trans (snd (l3r25RetainedChosenScopes inputs result) (renameForward (chosen result) actor) eventR memberR currentR) fixedBack)) row
