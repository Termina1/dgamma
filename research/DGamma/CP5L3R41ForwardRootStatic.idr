module DGamma.CP5L3R41ForwardRootStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23CurrentNativeFiber
import DGamma.CP5L3R41EndpointRootBirth
import DGamma.CP5L3R41RootMetadataFromBirth
import DGamma.CP5L3R41RootRetirementFromExternal
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5RootOrchestrationTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| For a left ordinary root, the current map guarantees residence and
||| fixes the raw name. Read root birth metadata and retirement through
||| the original SameExternalOrchestration, not the generated criterion.
public export
0 l3r41ForwardRootStatic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeL ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  fiberParent cell = Root ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  L3R41StaticDisposition inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
l3r41ForwardRootStatic {name} {key} {world} {error} {value} {nameEq} {keyEq} {endR} {tapeL} {tapeR}
    inputs empty alignedL alignedR uniqueL uniqueR actor stamp atSource cell found root ordinary =
  case leftCurrentGenerationMapped (endpointRenaming inputs) actor stamp atSource of
    Left vestigial => void (ordinary vestigial)
    Right (peerStamp ** (_, peerCurrent)) => case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
      scans => case l3r23CurrentNativeFiber (nativeRight scans) alignedR
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) peerStamp peerCurrent of
          (peer ** peerFound) => package peer peerFound
            (replace {p = \at => lookupFiber @{nameEq} at (registry endR) = Just peer}
              (leftLiveRootFixed (endpointRenaming inputs) actor cell found root) peerFound)
  where
    0 package : (peer : Fiber name key value world error) ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer ->
      lookupFiber @{nameEq} actor (registry endR) = Just peer ->
      L3R41StaticDisposition inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    package peer atImage atSame = case l3r41RootMetadataFromBirth tapeR alignedR empty uniqueR actor (fiberComponent cell)
      (rootActionForward name key world error value nameEq tapeL tapeR (sameExternalInputs inputs) (OInsert actor Root (fiberComponent cell))
        (l3r41EndpointRootBirth tapeL alignedL empty actor cell found root)) peer atSame of
          (peerRoot, metadata) => MkL3R41StaticDisposition (Left (cell ** peer ** (found, atImage, sym metadata,
            relate root peerRoot, l3r41RootRetirementFromExternal tapeL tapeR (sameExternalInputs inputs) empty
              alignedL alignedR uniqueL uniqueR actor cell found root peer atSame peerRoot)))
      where
        0 relate : {a, b : Parent name} -> a = Root -> b = Root ->
          ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) a b
        relate Refl Refl = RootsRelated
