module DGamma.R220Part1NonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeChosenRoster
import DGamma.CP5NativeEpisodeAlignment
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220NormalFormAlphabet
import DGamma.R220NormalFormInputs
import DGamma.R220NormalFormRoster
import DGamma.R220NormalFormSelection
import DGamma.R220NormalFormWord
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220SharedGuardNormalForm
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

private
0 readMinimum : {rank : Nat -> Nat} -> {valid : List Nat -> Type} ->
  {check : (word : List Nat) -> Maybe (valid word)} -> {attempts : List (List Nat)} -> {ids : List Nat} ->
  (found : LeastCheckedWord rank valid check attempts) ->
  (known : LeastCheckedWord rank valid check attempts ** selectedWord known = ids) -> selectedWord found = ids
readMinimum found (known ** exact) = trans (leastCheckedIDsUnique found known) exact

||| Specialize the general minimizer's uniqueness law to the same complete
||| domain and licensed verifier as the symbolic native readback.
export
0 licensedPairSearchIDs : (found : PairLeast) -> selectedWord found = pairNormalIDs
licensedPairSearchIDs found = readMinimum found (pairLeastFromAudit pairConcretePermit pairAttemptAccepted)

||| Apply the same exhaustive licensed minimizer used in Part (1) to the
||| exact fixture alphabet. One known accepted word supplies inhabitation;
||| it does not prescribe which result the general minimizer may select.
export
0 licensedPairViaGeneralMinimum : PairLeast
licensedPairViaGeneralMinimum = checkedChoiceFromOne
  {rank = pairRank} {valid = PairLicensed} {check = pairCheck pairConcretePermit}
  pairNormalDomain pairNormalIDs licensedPairPermutation pairAttemptAccepted
  (normalizeLicensedGuardChecked pairNames pairKeys r174ProvisionProtocol (r213PairCut 0)
    Refl pairEdge pairRank pairLabel pairConcretePermit pairNormalDomain)

||| The general minimum on the authenticated alphabet reads back precisely
||| the symbolic tape's eighteen IDs, without evaluating that search.
export
0 licensedPairGeneralMinimumReadback :
  selectedWord licensedPairViaGeneralMinimum =
  pairSelectedIDs (checkedSelection (fst licensedPairNormalFormReadback))
licensedPairGeneralMinimumReadback = trans (licensedPairSearchIDs licensedPairViaGeneralMinimum)
  (sym (fst (snd licensedPairNormalFormReadback)))

public export
0 PairAuditedForm : {endL, endR : PairState} ->
  {left : Transitions (r213PairCut 0) endL} -> {right : Transitions (r213PairCut 0) endR} ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) ->
  NativeEpisodeInputs r174ProvisionProtocol inputs -> Type
PairAuditedForm inputs cap = (form : PairCanonicalForm inputs cap **
  (pairSelectedIDs (checkedSelection (fst (snd form))) = pairNormalIDs,
   checkedCommonExecution (checkedSelection (fst (snd form))) = pairExplicitExecution))

private
0 observeAuditedPair : {endL, endR : PairState} ->
  {left : Transitions (r213PairCut 0) endL} -> {right : Transitions (r213PairCut 0) endR} ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) ->
  (cap : NativeEpisodeInputs r174ProvisionProtocol inputs) -> (roster : CommonGuardRoster inputs) ->
  (slots : List PairSlot) -> commonGuardSlots pairNames roster = slots -> PairSealed slots -> PairAuditedForm inputs cap
observeAuditedPair {left} {right} inputs cap roster _ Refl (picked ** readback) =
  ((roster ** picked ** observeNativeCommonCandidate pairNames pairKeys r174ProvisionProtocol left right inputs cap roster
    (deleteAllClosingEpisodesSpike pairNames pairKeys r174ProvisionProtocol left
      (MkCanonicalizationPremises (nativeLeftReplay cap)))
    (deleteAllClosingEpisodesSpike pairNames pairKeys r174ProvisionProtocol right
      (MkCanonicalizationPremises (nativeRightReplay cap))) picked) ** readback)

private
0 observeLicensedPair : (roster : CommonGuardRoster pairInputs) ->
  (slots : List PairSlot) -> commonGuardSlots pairNames roster = slots -> PairSealed slots ->
  PairAuditedForm pairInputs licensedPairNormalFormInputs
observeLicensedPair roster slots exact found =
  observeAuditedPair {endL = r213PairCut 18} {endR = fst r220BAPlan} {left = pairAB} {right = pairBA}
    pairInputs licensedPairNormalFormInputs roster slots exact found

||| Both general endpoint observations also hold on the exact symbolic
||| winning tape. The readback is retained when transporting its slot index.
export
0 licensedPairAuditedCanonicalForm : PairAuditedForm pairInputs licensedPairNormalFormInputs
licensedPairAuditedCanonicalForm = observeLicensedPair pairSharedRoster pairNormalSlots pairSharedAlphabet licensedPairNormalFormReadback

public export
0 pairWitnessExecution : {ids : List Nat} -> PairLicensed ids ->
  CertifiedActionTrace Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 0)
pairWitnessExecution witness = wordExecution (checkedWordRun (nativeGuardWord witness))

private
0 endpointFromWinningIDs : {ids : List Nat} -> (found : PairLicensed ids) -> ids = pairNormalIDs ->
  certifiedFinal (pairWitnessExecution found) = r213PairCut 18
endpointFromWinningIDs found Refl = canonicalWordSameEnd
  (wordEvidence (checkedWordRun (nativeGuardWord found))) licensedPairCheckedWord

public export
0 pairMinimumExecution : PairLeast -> CertifiedActionTrace Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 0)
pairMinimumExecution found = pairWitnessExecution {ids = selectedWord found} (selectedWitness found)

||| Equality of winning IDs fixes the actual endpoint, not just the
||| priority score. The native evaluator is deterministic on their labels.
export
0 licensedPairSearchEndpoint : (found : PairLeast) -> certifiedFinal (pairMinimumExecution found) = r213PairCut 18
licensedPairSearchEndpoint found = endpointFromWinningIDs {ids = selectedWord found} (selectedWitness found) (licensedPairSearchIDs found)

||| The concrete reference minimizer's execution reaches both original
||| endpoints literally; proving this does not evaluate that minimizer.
export
0 licensedPairGeneralMinimumEndpoints :
  (certifiedFinal (pairMinimumExecution licensedPairViaGeneralMinimum) = r213PairCut 18,
   certifiedFinal (pairMinimumExecution licensedPairViaGeneralMinimum) = fst r220BAPlan)
licensedPairGeneralMinimumEndpoints = both (pairMinimumExecution licensedPairViaGeneralMinimum)
  (licensedPairSearchEndpoint licensedPairViaGeneralMinimum) licensedPairNormalEnd
  where
    0 both : (tape : CertifiedActionTrace Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 0)) ->
      certifiedFinal tape = r213PairCut 18 -> fst r220BAPlan = r213PairCut 18 ->
      (certifiedFinal tape = r213PairCut 18, certifiedFinal tape = fst r220BAPlan)
    both _ exact originals = (exact, trans exact (sym originals))
