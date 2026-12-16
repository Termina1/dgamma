module DGamma.R220Part1NonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeChosenRoster
import DGamma.CP5NativeEpisodeAlignment
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220NormalFormInputs
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 PairCanonicalForm : {endL, endR : PairState} ->
  {left : Transitions (r213PairCut 0) endL} -> {right : Transitions (r213PairCut 0) endR} ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) ->
  NativeEpisodeInputs r174ProvisionProtocol inputs -> Type
PairCanonicalForm {left} {right} inputs cap =
  (roster : CommonGuardRoster inputs **
   picked : NativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) (commonGuardSlots pairNames roster) **
   CommonCandidateEndpointAgreement inputs
     (deleteAllClosingEpisodesSpike pairNames pairKeys r174ProvisionProtocol left (MkCanonicalizationPremises (nativeLeftReplay cap)))
     (deleteAllClosingEpisodesSpike pairNames pairKeys r174ProvisionProtocol right (MkCanonicalizationPremises (nativeRightReplay cap)))
     (certifiedFinal (checkedCommonExecution (checkedSelection picked))))

||| Repaired Theorem 73(1) on the actual R214 AB and R220 BA tapes.
||| Both endpoint observations are indexed by the one execution selected by
||| Part (1); the concrete schedule is not an input to this application.
export
0 licensedPairCanonicalForm : PairCanonicalForm pairInputs licensedPairNormalFormInputs
licensedPairCanonicalForm = nativeTheorem73Part1 {name = Nat} {key = ToyKey} {world = ToyRuntime} {error = String} {value = ToyValue}
  pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) {endL = r213PairCut 18} {endR = fst r220BAPlan}
  pairAB pairBA pairInputs licensedPairNormalFormInputs
