module DGamma.CP5L3R41BackwardRootStatic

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

||| For a right ordinary root, the current map guarantees residence and
||| fixes the raw name. Read root birth metadata and retirement through
||| the original SameExternalOrchestration, not the generated criterion.
public export
0 l3r41BackwardRootStatic :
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
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
  fiberParent cell = Root ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  L3R41StaticDisposition inputs (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) actor
l3r41BackwardRootStatic {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {tapeL} {tapeR}
    inputs empty alignedL alignedR uniqueL uniqueR actor stamp atSource cell found root ordinary =
  case rightCurrentGenerationMapped (endpointRenaming inputs) actor stamp atSource of
    Left vestigial => void (ordinary vestigial)
    Right (peerStamp ** (_, peerCurrent)) => case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
      scans => case l3r23CurrentNativeFiber (nativeLeft scans) alignedL
        (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) peerStamp peerCurrent of
          (peer ** peerFound) => package peer peerFound
            (replace {p = \at => lookupFiber @{nameEq} at (registry endL) = Just peer}
              (rightLiveRootFixed (endpointRenaming inputs) actor cell found root) peerFound)
  where
    0 package : (peer : Fiber name key value world error) ->
      lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL) = Just peer ->
      lookupFiber @{nameEq} actor (registry endL) = Just peer ->
      L3R41StaticDisposition inputs (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) actor
    package peer atPreimage atSame = case l3r41RootMetadataFromBirth tapeL alignedL empty uniqueL actor (fiberComponent cell)
      (rootActionBackward name key world error value nameEq tapeL tapeR (sameExternalInputs inputs) (OInsert actor Root (fiberComponent cell))
        (l3r41EndpointRootBirth tapeR alignedR empty actor cell found root)) peer atSame of
          (peerRoot, metadata) => MkL3R41StaticDisposition (Left (peer ** cell ** (atPreimage, found, metadata,
            relate peerRoot root, l3r41RootRetirementFromExternal tapeL tapeR (sameExternalInputs inputs) empty
              alignedL alignedR uniqueL uniqueR actor peer atSame peerRoot cell found root)))
      where
        0 relate : {a, b : Parent name} -> a = Root -> b = Root ->
          ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) a b
        relate Refl Refl = RootsRelated
