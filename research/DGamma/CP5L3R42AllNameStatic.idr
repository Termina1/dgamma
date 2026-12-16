module DGamma.CP5L3R42AllNameStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R41GeneratedStaticCriterion
import DGamma.CP5L3R41GeneratedStaticDemand
import DGamma.CP5L3R41ReadGeneratedStatic
import DGamma.CP5L3R41ReadStaticLookup
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R41StaticLookup
import DGamma.CP5L3R42BackwardRootStatic
import DGamma.CP5L3R42ForwardRootStatic
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| All-name static rows at the original input map, including raw-name reuse.
||| The checked root spine handles either ordinary root query; the unchanged
||| R41 criterion handles either ordinary generated query. Genuine original
||| lookups and vestigial decisions supply the remaining four dispositions.
public export
0 l3r42AllNameStatic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R41GeneratedStaticDemand inputs -> (selected : name) ->
  L3R41StaticDisposition inputs selected (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
l3r42AllNameStatic {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {endR}
    inputs empty alignedL alignedR generated selected =
  case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    scans => fromQueries (renameForward (currentNameBijection (endpointRenaming inputs)) selected) Refl
      (l3r41ReadStaticLookup (nativeLeft scans) alignedL empty selected)
      (l3r41ReadStaticLookup (nativeRight scans) alignedR empty (renameForward (currentNameBijection (endpointRenaming inputs)) selected))
  where
    0 leftAt : (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
      (cell : Fiber name key value world error) -> lookupFiber @{nameEq} selected (registry endL) = Just cell ->
      Not (VestigialEndpointGeneration name key world error value nameEq keyEq (leftFinalGenerations (generatedRegistrationTree inputs))
        (leftDeletedGenerations (generatedRegistrationTree inputs)) selected endL) ->
      (parent : Parent name) -> fiberParent cell = parent ->
      L3R41StaticDisposition inputs selected (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
    leftAt _ _ cell found _ Root root = l3r42ForwardRootStatic inputs empty alignedL alignedR selected cell found root
    leftAt stamp current cell found ordinary (ChildOf parent) child = MkL3R41StaticDisposition
      (Left (l3r41ReadGeneratedStatic inputs alignedL alignedR (generatedFromLeft generated selected stamp current cell found parent child ordinary)))

    0 rightAt : (actor : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
      (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
      Not (VestigialEndpointGeneration name key world error value nameEq keyEq (rightFinalGenerations (generatedRegistrationTree inputs))
        (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
      (parent : Parent name) -> fiberParent cell = parent ->
      L3R41StaticDisposition inputs (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) actor
    rightAt actor _ _ cell found _ Root root = l3r42BackwardRootStatic inputs empty alignedL alignedR actor cell found root
    rightAt actor stamp current cell found ordinary (ChildOf parent) child = MkL3R41StaticDisposition
      (Left (l3r41ReadGeneratedStatic inputs alignedL alignedR (generatedFromRight generated actor stamp current cell found parent child ordinary)))

    0 fromQueries : (image : name) -> renameForward (currentNameBijection (endpointRenaming inputs)) selected = image ->
      L3R41StaticLookup nameEq keyEq (leftFinalGenerations (generatedRegistrationTree inputs))
        (leftDeletedGenerations (generatedRegistrationTree inputs)) endL selected ->
      L3R41StaticLookup nameEq keyEq (rightFinalGenerations (generatedRegistrationTree inputs))
        (rightDeletedGenerations (generatedRegistrationTree inputs)) endR image ->
      L3R41StaticDisposition inputs selected (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
    fromQueries _ Refl leftView rightView = case staticLookupCase leftView of
      Right (Right (stamp ** cell ** (current, found, ordinary))) => leftAt stamp current cell found ordinary (fiberParent cell) Refl
      Left absentL => case staticLookupCase rightView of
        Left absentR => MkL3R41StaticDisposition (Right (Left (absentL, absentR)))
        Right (Left inertR) => MkL3R41StaticDisposition (Right (Right (Right (Left (absentL, inertR)))))
        Right (Right (stamp ** cell ** (current, found, ordinary))) => useRight stamp current cell found ordinary
      Right (Left inertL) => case staticLookupCase rightView of
        Left absentR => MkL3R41StaticDisposition (Right (Right (Left (inertL, absentR))))
        Right (Left inertR) => MkL3R41StaticDisposition (Right (Right (Right (Right (inertL, inertR)))))
        Right (Right (stamp ** cell ** (current, found, ordinary))) => useRight stamp current cell found ordinary
      where
        0 useRight : (stamp : RegistrationGeneration name) ->
          lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
            (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
          (cell : Fiber name key value world error) ->
          lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) selected) (registry endR) = Just cell ->
          Not (VestigialEndpointGeneration name key world error value nameEq keyEq (rightFinalGenerations (generatedRegistrationTree inputs))
            (rightDeletedGenerations (generatedRegistrationTree inputs)) (renameForward (currentNameBijection (endpointRenaming inputs)) selected) endR) ->
          L3R41StaticDisposition inputs selected (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
        useRight stamp current cell found ordinary =
          replace {p = \at => L3R41StaticDisposition inputs at (renameForward (currentNameBijection (endpointRenaming inputs)) selected)}
            (renameLeftInverse (currentNameBijection (endpointRenaming inputs)) selected)
            (rightAt (renameForward (currentNameBijection (endpointRenaming inputs)) selected) stamp current cell found ordinary (fiberParent cell) Refl)
