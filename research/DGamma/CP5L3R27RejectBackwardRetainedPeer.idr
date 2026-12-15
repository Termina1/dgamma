module DGamma.CP5L3R27RejectBackwardRetainedPeer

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

||| Use the retained left row's forward scope, its actual R25 resident
||| right match, and the chosen inverse at the right closing row.
public export
0 l3r27RejectBackwardRetainedPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) -> (actor : name) ->
  (eventL, eventR : RegistrationEvent name key world error value) ->
  Elem eventL (leftEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))) ->
  Elem eventR (rightEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))) ->
  lookupCurrentGeneration @{nameEq} (renameBackward (chosen result) actor)
    (leftFinalGenerations (generatedRegistrationTree inputs)) = Just (eventChildGeneration eventL) ->
  renameForward (currentNameBijection (endpointRenaming inputs)) (renameBackward (chosen result) actor) = eventChild eventR ->
  L3R24ResidentPeer nameEq finalR (rightFinalIndex (generatedRegistrationTree inputs)) eventR ->
  Not (L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR actor)
l3r27RejectBackwardRetainedPeer inputs result actor eventL eventR memberL memberR currentL fixedFwd livingR row =
  l3r27RejectClosingAtResident (nativeRight (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))))
    eventR memberR livingR (trans (sym (renameRightInverse (chosen result) actor))
      (trans (fst (l3r25RetainedChosenScopes inputs result) (renameBackward (chosen result) actor) eventL memberL currentL) fixedFwd)) row
