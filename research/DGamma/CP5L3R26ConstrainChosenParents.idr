module DGamma.CP5L3R26ConstrainChosenParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R25FinalRetainedPair
import DGamma.CP5L3R25RetainedChosenScopes
import DGamma.CP5L3R25RetainedNotDiscarded
import DGamma.CP5L3R26ChosenRetainedParents
import DGamma.CP5L3R26ParentImageFromControl
import DGamma.CP5L3R26ReadResidentEndpointControl
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Scope pins the child coordinate, not the parent. The supplied chosen
||| endpoint's own ordinary control at exactly that child pins the parent
||| via the two literal R25 cells, even if a parent's own birth is discarded.
public export
0 l3r26ConstrainChosenParents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) ->
  {eventL, eventR : RegistrationEvent name key world error value} ->
  {0 matched : RegistrationEventMatch (generatedGenerationBijection inputs) eventL eventR} ->
  Elem eventL (leftEvents (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)))) ->
  lookupCurrentGeneration @{nameEq} (eventChild eventL) (leftFinalGenerations (generatedRegistrationTree inputs)) =
    Just (eventChildGeneration eventL) ->
  renameForward (currentNameBijection (endpointRenaming inputs)) (eventChild eventL) = eventChild eventR ->
  (pair : L3R25FinalRetainedPair nameEq (currentNameBijection (endpointRenaming inputs)) finalL finalR
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs)) matched) ->
  L3R26ChosenRetainedParents (chosen result) pair
l3r26ConstrainChosenParents {nameEq} {finalR} {eventL} {eventR} inputs result member found fixedChild pair =
  read (trans (fst (l3r25RetainedChosenScopes inputs result) (eventChild eventL) eventL member found) fixedChild)
  where
    0 read : renameForward (chosen result) (eventChild eventL) = eventChild eventR ->
      L3R26ChosenRetainedParents (chosen result) pair
    read childForward = case l3r26ParentImageFromControl (eventParent eventL) (eventParent eventR)
      (finalParentL pair) (finalParentR pair)
      (l3r26ReadResidentEndpointControl (eventChildGeneration eventL) found
        (l3r25RetainedNotDiscarded (nativeLeft (l3r22ProjectPairedScan
          (generationTraceCorrespondence (generatedRegistrationTree inputs)))) eventL member)
        (finalChildL pair) (finalChildR pair) (finalReadL pair)
        (trans (cong (\actor => lookupFiber @{nameEq} actor (registry finalR)) childForward) (finalReadR pair))
        (controlsModuloVestigial (chosenEndpoint result) (eventChild eventL))) of
          (related, parentForward, parentBackward) =>
            MkL3R26ChosenRetainedParents childForward
              (trans (cong (renameBackward (chosen result)) (sym childForward))
                (renameLeftInverse (chosen result) (eventChild eventL)))
              related parentForward parentBackward
              (trans parentForward (sym (finalParentForward pair)))
              (trans parentBackward (sym (finalParentBackward pair)))
