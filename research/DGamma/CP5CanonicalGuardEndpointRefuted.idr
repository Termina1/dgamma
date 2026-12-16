module DGamma.CP5CanonicalGuardEndpointRefuted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33ActualPremises
import DGamma.CP5L3R33FixedEndpointBlocked
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import Decidable.Equality

%default total
%unbound_implicits off

||| Weakening the *shape* of the canonical schedule leaves this necessary
||| endpoint consequence of Theorem 73(2) unchanged. It uses exactly CP3's
||| positive hypotheses, including native `TraceIndependent`, and requires no
||| particular intermediate schedule, placement, or local transposition.
public export
GuardPreservingEndpointGoal : (name, key : Type) -> (value : key -> Type) -> (world, error : Type) -> Type
GuardPreservingEndpointGoal name key value world error =
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial, endL, endR : SystemState name key value world error) ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  RegistrationDiscipline protocol nameEq left -> RegistrationDiscipline protocol nameEq right ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq left -> TraceComponentsTotal nameEq keyEq right ->
  TraceIndependent name key world error value keyEq left -> TraceIndependent name key world error value keyEq right ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (tree : RegistrationCorrespondenceByGeneration nameEq (generatedGenerationBijection inputs) left right **
    SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq tree
      (currentNameBijection (endpointRenaming inputs)))

||| A final generated retirement is omitted by the native root-only input
||| projection. The R33 pair has independent effects and a common ranked
||| catalog, yet one original endpoint has child 2 active and the other has
||| it retired. No choice of intermediate form can change this comparison.
export
0 guardPreservingEndpointRefuted : Not (GuardPreservingEndpointGoal Nat Void (const Unit) Unit Void)
guardPreservingEndpointRefuted candidate = case l3r33SameInputs of
  (inputs ** (_, currentIsIdentity, _, _)) => case apply l3r33ActualPremises inputs of
    (tree ** endpoint) => l3r33FixedEndpointBlocked tree
      (replace {p = SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search) tree} currentIsIdentity endpoint)
  where
    0 apply : {initial, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
      {left : Transitions initial endL} -> {right : Transitions initial endR} ->
      L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol left right ->
      (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search) left right) ->
      (tree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) (generatedGenerationBijection inputs) left right **
        SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
          (the (DecEq Nat) %search) (the (DecEq Void) %search) tree (currentNameBijection (endpointRenaming inputs)))
    apply {initial} {endL} {endR} {left} {right} premises inputs =
      candidate (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol initial endL endR left right
        (alignedLeft premises) (alignedRight premises) (disciplinedLeft premises) (disciplinedRight premises)
        (initialWellFormed premises) (initialEmpty premises) (quietLeft premises) (quietRight premises)
        (healthyLeft premises) (healthyRight premises) (totalLeft premises) (totalRight premises)
        (independentLeft premises) (independentRight premises) inputs

export
0 nativeConfluenceImpliesEndpoint : {name, key, world, error : Type} -> {value : key -> Type} ->
  confluenceTheorem name key value world error -> GuardPreservingEndpointGoal name key value world error
nativeConfluenceImpliesEndpoint candidate =
  \nEq, kEq, p, initial, endL, endR, left, right, alignL, alignR, discL, discR, wf, empty, qL, qR, hL, hR, tL, tR, iL, iR, inputs =>
    case candidate nEq kEq p initial endL endR left right alignL alignR discL discR wf empty qL qR hL hR tL tR iL iR inputs of
      result => (finalRegistrationCorrespondence result ** finalEndpointsEquivalent result)

export
0 nativeConfluenceRefuted : Not (confluenceTheorem Nat Void (const Unit) Unit Void)
nativeConfluenceRefuted candidate = guardPreservingEndpointRefuted (nativeConfluenceImpliesEndpoint candidate)
