module DGamma.AllPremiseConfluence

import DGamma.AllPremiseCapital
import DGamma.AllPremiseProtocol
import DGamma.AllPremiseTape
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalIndependentMinimum
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5NativeChosenRoster
import DGamma.CP5NativeReplayFromTrace
import DGamma.CP5O20ChainCurrentDisappearanceSpike
import DGamma.CP5Theorem73
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

0 premises : {end : W} -> (tape : Transitions cut0 end) ->
  (0 capital : Capital tape) ->
  (0 q : quiet @{names} @{keys} end = True) -> (0 healthy : noFailedFibers end = True) ->
  (0 ind : TraceIndependent Nat () () Void (const ()) keys tape) ->
  CanonicalizationPremises Nat () () Void (const ()) protocol names keys tape
premises tape capital q healthy ind = MkCanonicalizationPremises
  (nativeReplayFromTrace names keys protocol tape (aligned capital) (disciplined capital)
    Refl Refl q healthy (provisionTotal capital) ind)

export
0 reduction : {end : W} -> (tape : Transitions cut0 end) ->
  (0 capital : Capital tape) ->
  (0 q : quiet @{names} @{keys} end = True) -> (0 healthy : noFailedFibers end = True) ->
  (0 ind : TraceIndependent Nat () () Void (const ()) keys tape) ->
  ClosingFreeReduction Nat () () Void (const ()) protocol names keys tape
reduction tape capital q healthy ind = deleteAllClosingEpisodesSpike names keys protocol tape
  (premises tape capital q healthy ind)

||| Nominal envelope retains the *exact* selected execution and its two
||| conclusions. Its type at the fixture does not unfold the deletion scan.
public export
record CanonicalApplication {endL, endR : W}
  (left : Transitions cut0 endL) (right : Transitions cut0 endR)
  (0 inputs : SameOrchestrationModuloGenerated names keys left right)
  (0 leftReduction : ClosingFreeReduction Nat () () Void (const ()) protocol names keys left)
  (0 rightReduction : ClosingFreeReduction Nat () () Void (const ()) protocol names keys right) where
  constructor MkCanonicalApplication
  0 conclusion : (roster : CommonGuardRoster inputs **
    picked : NativeCommonCandidate names keys protocol cut0 (commonGuardSlots names roster) **
    CommonCandidateEndpointAgreement inputs leftReduction rightReduction
      (certifiedFinal (checkedCommonExecution (checkedSelection picked))))

public export
record ConfluenceApplication {endL, endR : W} (0 mapping : NameBijection Nat)
  (0 goneL, goneR : List Nat) where
  constructor MkConfluenceApplication
  0 conclusion :
    (pruningL : PrunedRegistry Nat () () Void (const ()) names goneL goneL (registry endL) **
     pruningR : PrunedRegistry Nat () () Void (const ()) names goneR goneR (registry endR) **
     (SystemEquivalentByRenaming Nat () () Void (const ()) names keys mapping
       (MkSystemState (worldState endL) (prunedRegistry pruningL))
       (MkSystemState (worldState endR) (prunedRegistry pruningR)),
      L3R64MappedProjectedCut mapping (projectEffectState @{names} endL) (projectEffectState @{names} endR)))

export
0 applyCanonical : {endL, endR : W} ->
  (left : Transitions cut0 endL) -> (right : Transitions cut0 endR) ->
  (0 leftCap : Capital left) -> (0 rightCap : Capital right) ->
  (0 qL : quiet @{names} @{keys} endL = True) -> (0 qR : quiet @{names} @{keys} endR = True) ->
  (0 hL : noFailedFibers endL = True) -> (0 hR : noFailedFibers endR = True) ->
  (0 iL : TraceIndependent Nat () () Void (const ()) keys left) ->
  (0 iR : TraceIndependent Nat () () Void (const ()) keys right) ->
  (inputs : SameOrchestrationModuloGenerated names keys left right) ->
  (0 uL : UniqueRawNameInsertions Nat () () Void (const ()) names keys left) ->
  (0 uR : UniqueRawNameInsertions Nat () () Void (const ()) names keys right) ->
  (0 a9 : GeneratedOrchestrationPaired Nat () () Void (const ()) names left right (generatedGenerationBijection inputs)) ->
  CanonicalApplication left right inputs (reduction left leftCap qL hL iL) (reduction right rightCap qR hR iR)
applyCanonical left right leftCap rightCap qL qR hL hR iL iR inputs uL uR a9 =
  MkCanonicalApplication (theorem73CanonicalFormOrderFree names keys protocol left right
    (aligned leftCap) (aligned rightCap) (disciplined leftCap) (disciplined rightCap)
    Refl Refl qL qR hL hR (provisionTotal leftCap) (provisionTotal rightCap) iL iR inputs uL uR a9)

export
0 applyConfluence : {endL, endR : W} ->
  (left : Transitions cut0 endL) -> (right : Transitions cut0 endR) ->
  (0 leftCap : Capital left) -> (0 rightCap : Capital right) ->
  (0 qL : quiet @{names} @{keys} endL = True) -> (0 qR : quiet @{names} @{keys} endR = True) ->
  (0 hL : noFailedFibers endL = True) -> (0 hR : noFailedFibers endR = True) ->
  (0 iL : TraceIndependent Nat () () Void (const ()) keys left) ->
  (0 iR : TraceIndependent Nat () () Void (const ()) keys right) ->
  (inputs : SameOrchestrationModuloGenerated names keys left right) ->
  (0 uL : UniqueRawNameInsertions Nat () () Void (const ()) names keys left) ->
  (0 uR : UniqueRawNameInsertions Nat () () Void (const ()) names keys right) ->
  (0 a9 : GeneratedOrchestrationPaired Nat () () Void (const ()) names left right (generatedGenerationBijection inputs)) ->
  ConfluenceApplication {endL} {endR} (currentNameBijection (endpointRenaming inputs))
    (endpointWithdrawnNames (cumulativeEndpoint (reduction left leftCap qL hL iL)))
    (endpointWithdrawnNames (cumulativeEndpoint (reduction right rightCap qR hR iR)))
applyConfluence left right leftCap rightCap qL qR hL hR iL iR inputs uL uR a9 =
  MkConfluenceApplication (theorem73ConfluenceOrderFree names keys protocol left right
    (aligned leftCap) (aligned rightCap) (disciplined leftCap) (disciplined rightCap)
    Refl Refl qL qR hL hR (provisionTotal leftCap) (provisionTotal rightCap) iL iR inputs uL uR a9)

||| Nominal wrapper for the evidence that the actual Part-(2) pruning list
||| contains a particular raw name. Proof uses the deletion derivation's
||| semantic disappearance theorem, not normalization of the scanner.
public export
record PrunesActor (actor : Nat) (0 gone : List Nat) where
  constructor MkPrunesActor
  0 prunesMember : Elem actor gone

0 notBoth : (fiber : Actor) -> FiberControlMaybeRelated (Just fiber) Nothing -> Void
notBoth _ NoControlFibers impossible
notBoth _ (SomeControlFibers _) impossible

0 omittedByReduction : {end : W} -> (tape : Transitions cut0 end) ->
  (0 p : CanonicalizationPremises Nat () () Void (const ()) protocol names keys tape) ->
  (0 execution : ClosingFreeReduction Nat () () Void (const ()) protocol names keys tape) ->
  (0 unique : UniqueRawNameInsertions Nat () () Void (const ()) names keys tape) ->
  (birth : RegistrationGeneration Nat) ->
  (0 classified : DeletedGenerationClassification Nat () () Void (const ()) names tape birth) ->
  (fiber : Actor) -> lookupFiber @{names} (generationName birth) (registry end) = Just fiber ->
  PrunesActor (generationName birth) (endpointWithdrawnNames (cumulativeEndpoint execution))
omittedByReduction tape p execution unique birth classified fiber found =
  case isElem (generationName birth) (endpointWithdrawnNames (cumulativeEndpoint execution)) of
    Yes present => MkPrunesActor present
    No outside =>
      let 0 absent = o20ClassifiedChainAbsent Nat () () Void (const ()) protocol names keys %search
            tape (reducedTrace execution) p (reductionDeletionDerivation execution) (reducedClosingFree execution)
            unique birth classified
          0 related = endpointControlsOutside (cumulativeEndpoint execution) (generationName birth) outside in
      void (notBoth fiber (replace {p = \after => FiberControlMaybeRelated (Just fiber) after} absent
        (replace {p = \before => FiberControlMaybeRelated before
          (lookupFiber @{names} (generationName birth) (registry (reducedFinal execution)))} found related)))

export
0 classifyPruning : {end : W} -> (tape : Transitions cut0 end) ->
  (0 capital : Capital tape) -> (0 q : quiet @{names} @{keys} end = True) -> (0 healthy : noFailedFibers end = True) ->
  (0 ind : TraceIndependent Nat () () Void (const ()) keys tape) ->
  (0 unique : UniqueRawNameInsertions Nat () () Void (const ()) names keys tape) ->
  (birth : RegistrationGeneration Nat) ->
  (0 classified : DeletedGenerationClassification Nat () () Void (const ()) names tape birth) ->
  (fiber : Actor) -> lookupFiber @{names} (generationName birth) (registry end) = Just fiber ->
  PrunesActor (generationName birth) (endpointWithdrawnNames (cumulativeEndpoint (reduction tape capital q healthy ind)))
classifyPruning tape capital q healthy ind unique birth classified fiber found =
  omittedByReduction tape (premises tape capital q healthy ind) (reduction tape capital q healthy ind)
    unique birth classified fiber found
