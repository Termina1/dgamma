module DGamma.CP5L3R25RetainedChosenScopes

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R25RejectClosingScope
import DGamma.CP5L3R25RetainedNotDiscarded
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Any supplied chosen result must agree with the original input map in
||| the queried direction at a retained live row. This does not require the
||| other rows' discarded lists to be empty, nor does it produce a result.
public export
0 l3r25RetainedChosenScopes :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) ->
  ( (actor : name) -> (event : RegistrationEvent name key world error value) ->
      Elem event (leftEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))) ->
      lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) =
        Just (eventChildGeneration event) ->
      renameForward (chosen result) actor = renameForward (currentNameBijection (endpointRenaming inputs)) actor,
    (actor : name) -> (event : RegistrationEvent name key world error value) ->
      Elem event (rightEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))) ->
      lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) =
        Just (eventChildGeneration event) ->
      renameBackward (chosen result) actor = renameBackward (currentNameBijection (endpointRenaming inputs)) actor )
l3r25RetainedChosenScopes inputs result =
  ( \actor, event, member, found => case forwardScope result actor of
      Left same => same
      Right (closing, _) => void (l3r25RejectClosingScope found
        (l3r25RetainedNotDiscarded (nativeLeft (l3r22ProjectPairedScan
          (generationTraceCorrespondence (generatedRegistrationTree inputs)))) event member) closing),
    \actor, event, member, found => case backwardScope result actor of
      Left same => same
      Right (closing, _) => void (l3r25RejectClosingScope found
        (l3r25RetainedNotDiscarded (nativeRight (l3r22ProjectPairedScan
          (generationTraceCorrespondence (generatedRegistrationTree inputs)))) event member) closing) )
