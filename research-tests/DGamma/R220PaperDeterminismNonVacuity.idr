module DGamma.R220PaperDeterminismNonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5NativeChosenRoster
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeReplayFromTrace
import DGamma.CP5Theorem73
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220IndependentRosters
import DGamma.R220NormalFormInputs
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 pairPaperWord : {endL, endR : PairState} ->
  (left : Transitions (r213PairCut 0) endL) -> (right : Transitions (r213PairCut 0) endR) ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) -> NativeEpisodeInputs r174ProvisionProtocol inputs -> List PairAction
pairPaperWord left right inputs cap = normalizedNativeActions (fst (snd
  (theorem73CanonicalFormOrderFree pairNames pairKeys r174ProvisionProtocol left right
    (replayAligned (nativeLeftReplay cap)) (replayAligned (nativeRightReplay cap))
    (replayDiscipline (nativeLeftReplay cap)) (replayDiscipline (nativeRightReplay cap))
    (replayInitialWellFormed (nativeLeftReplay cap)) (replayInitialEmpty (nativeLeftReplay cap))
    (replayQuiet (nativeLeftReplay cap)) (replayQuiet (nativeRightReplay cap))
    (replayNoFailure (nativeLeftReplay cap)) (replayNoFailure (nativeRightReplay cap))
    (replayTotal (nativeLeftReplay cap)) (replayTotal (nativeRightReplay cap))
    (replayIndependent (nativeLeftReplay cap)) (replayIndependent (nativeRightReplay cap)) inputs
    (nativeLeftUnique cap) (nativeRightUnique cap) (nativePaired cap))))

private
0 applyPaperDeterminism : {endL, endR : PairState} ->
  (left : Transitions (r213PairCut 0) endL) -> (right : Transitions (r213PairCut 0) endR) ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) -> (cap : NativeEpisodeInputs r174ProvisionProtocol inputs) ->
  (rho : NameBijection Nat **
    map (renamedGuardAction rho) (pairPaperWord right left (reverseOrchestrationInputs inputs) (reverseEpisodeInputs inputs cap)) =
    pairPaperWord left right inputs cap)
applyPaperDeterminism left right inputs cap@(MkNativeEpisodeInputs replayL replayR freshL freshR paired) =
  case theorem73CanonicalFormOrderFreeDeterministic pairNames pairKeys r174ProvisionProtocol left right
    (replayAligned replayL) (replayAligned replayR) (replayDiscipline replayL) (replayDiscipline replayR)
    (replayInitialWellFormed replayL) (replayInitialEmpty replayL) (replayQuiet replayL) (replayQuiet replayR)
    (replayNoFailure replayL) (replayNoFailure replayR) (replayTotal replayL) (replayTotal replayR)
    (replayIndependent replayL) (replayIndependent replayR) inputs freshL freshR paired of
    (tapeMap ** agrees) => (tapeNameBijection tapeMap ** trans
      (cong (map (renamedGuardAction (tapeNameBijection tapeMap))) (trans
        (cong (pairPaperWord right left (reverseOrchestrationInputs inputs))
          (reverseEpisodeInputsReadback inputs replayL replayR freshL freshR paired))
        (cong2 leftFor (sameProof (replayInitialWellFormed replayR) (replayInitialWellFormed replayL))
          (sameProof (replayInitialEmpty replayR) (replayInitialEmpty replayL))))) agrees)
  where
    0 sameProof : {a : Type} -> {x, y : a} -> (0 p, q : x = y) -> p = q
    sameProof Refl Refl = Refl

    0 leftFor : registryWellFormed @{pairNames} @{pairKeys} (r213PairCut 0) = True -> bindings (registry (r213PairCut 0)) = [] -> List PairAction
    leftFor formed empty = normalizedNativeActions (fst (snd
      (theorem73CanonicalFormOrderFree pairNames pairKeys r174ProvisionProtocol right left
        (replayAligned replayR) (replayAligned replayL) (replayDiscipline replayR) (replayDiscipline replayL)
        formed empty (replayQuiet replayR) (replayQuiet replayL) (replayNoFailure replayR) (replayNoFailure replayL)
        (replayTotal replayR) (replayTotal replayL) (replayIndependent replayR) (replayIndependent replayL)
        (reverseOrchestrationInputs inputs) freshR freshL (reverseGeneratedControls inputs paired))))

||| Directly instantiate the paper-facing determinism theorem on both
||| licensed eighteen-edge originals. The independent audit in
||| R220IndependentRosters also identifies their common winning tape.
export
0 licensedPairPaperWordDeterminism :
  (rho : NameBijection Nat **
    map (renamedGuardAction rho) (pairPaperWord pairBA pairAB pairInputsInAB pairCapitalInAB) =
      pairPaperWord pairAB pairBA pairInputs licensedPairNormalFormInputs)
licensedPairPaperWordDeterminism = applyPaperDeterminism pairAB pairBA pairInputs licensedPairNormalFormInputs
