module DGamma.CP5L3R41AllNameStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R41BackwardRootStatic
import DGamma.CP5L3R41ForwardRootStatic
import DGamma.CP5L3R41GeneratedStaticCriterion
import DGamma.CP5L3R41GeneratedStaticDemand
import DGamma.CP5L3R41ReadGeneratedStatic
import DGamma.CP5L3R41ReadStaticLookup
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R41StaticLookup
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| All raw names at the fixed original input map, with no supplied result,
||| endpoint relation, or preclassified domains. Missing and inert cases
||| come from the actual original lookups and scans. A non-vestigial hit on
||| either side uses its native root or generated branch. Static only.
public export
0 l3r41AllNameStatic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeL ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeR ->
  L3R41GeneratedStaticDemand inputs -> (selected : name) ->
  L3R41StaticDisposition inputs selected (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
l3r41AllNameStatic {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {endR}
    inputs empty alignedL alignedR uniqueL uniqueR generated selected =
  case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    scans => pairViews
      (l3r41ReadStaticLookup (nativeLeft scans) alignedL empty selected)
      (l3r41ReadStaticLookup (nativeRight scans) alignedR empty (renameForward (currentNameBijection (endpointRenaming inputs)) selected))
  where
    0 leftOrdinary : (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
      (cell : Fiber name key value world error) -> lookupFiber @{nameEq} selected (registry endL) = Just cell ->
      Not (VestigialEndpointGeneration name key world error value nameEq keyEq
        (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) selected endL) ->
      (parent : Parent name) -> fiberParent cell = parent ->
      L3R41StaticDisposition inputs selected (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
    leftOrdinary stamp current cell found ordinary Root exact =
      l3r41ForwardRootStatic inputs empty alignedL alignedR uniqueL uniqueR selected stamp current cell found exact ordinary
    leftOrdinary stamp current cell found ordinary (ChildOf parent) exact = MkL3R41StaticDisposition (Left
      (l3r41ReadGeneratedStatic inputs alignedL alignedR (generatedFromLeft generated selected stamp current cell found parent exact ordinary)))

    0 rightOrdinary : (actor : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
      (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
      Not (VestigialEndpointGeneration name key world error value nameEq keyEq
        (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
      (parent : Parent name) -> fiberParent cell = parent ->
      L3R41StaticDisposition inputs (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) actor
    rightOrdinary actor stamp current cell found ordinary Root exact =
      l3r41BackwardRootStatic inputs empty alignedL alignedR uniqueL uniqueR actor stamp current cell found exact ordinary
    rightOrdinary actor stamp current cell found ordinary (ChildOf parent) exact = MkL3R41StaticDisposition (Left
      (l3r41ReadGeneratedStatic inputs alignedL alignedR (generatedFromRight generated actor stamp current cell found parent exact ordinary)))

    0 pairViews : L3R41StaticLookup nameEq keyEq (leftFinalGenerations (generatedRegistrationTree inputs))
        (leftDeletedGenerations (generatedRegistrationTree inputs)) endL selected ->
      L3R41StaticLookup nameEq keyEq (rightFinalGenerations (generatedRegistrationTree inputs))
        (rightDeletedGenerations (generatedRegistrationTree inputs)) endR (renameForward (currentNameBijection (endpointRenaming inputs)) selected) ->
      L3R41StaticDisposition inputs selected (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
    pairViews leftView rightView = case (staticLookupCase leftView, staticLookupCase rightView) of
      (Left absentL, Left absentR) => MkL3R41StaticDisposition (Right (Left (absentL, absentR)))
      (Right (Left inertL), Left absentR) => MkL3R41StaticDisposition (Right (Right (Left (inertL, absentR))))
      (Left absentL, Right (Left inertR)) => MkL3R41StaticDisposition (Right (Right (Right (Left (absentL, inertR)))))
      (Right (Left inertL), Right (Left inertR)) => MkL3R41StaticDisposition (Right (Right (Right (Right (inertL, inertR)))))
      (Right (Right (stamp ** cell ** (current, found, ordinary))), _) =>
        leftOrdinary stamp current cell found ordinary (fiberParent cell) Refl
      (_, Right (Right (stamp ** cell ** (current, found, ordinary)))) =>
        replace {p = \at => L3R41StaticDisposition inputs at (renameForward (currentNameBijection (endpointRenaming inputs)) selected)}
          (renameLeftInverse (currentNameBijection (endpointRenaming inputs)) selected)
          (rightOrdinary (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
            stamp current cell found ordinary (fiberParent cell) Refl)
