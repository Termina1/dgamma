module DGamma.R220NormalFormSelection

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalSelectedMetadata
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220NormalFormPriority
import DGamma.R220NormalFormTape
import DGamma.R220NormalFormWord
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
PairLicensed : List Nat -> Type
PairLicensed = LicensedGuardWord Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol pairNames pairKeys
  (r213PairCut 0) pairEdge pairLabel

public export
0 pairCheck : ((id : Nat) -> ActionCatalogEntries r174ProvisionProtocol (pairLabel id)) -> (ids : List Nat) -> Maybe (PairLicensed ids)
pairCheck = checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) Refl pairEdge pairLabel

||| Build the least-word certificate directly from a single accepted run
||| and the local support-priority audit. The list of permutations occurs
||| only in types/erased proofs; the implementation never enumerates it.
export
0 pairLeastFromAudit : (permits : (id : Nat) -> ActionCatalogEntries r174ProvisionProtocol (pairLabel id)) ->
  isJust (pairCheck permits pairNormalIDs) = True ->
  (best : LeastCheckedWord pairRank PairLicensed (pairCheck permits) (allOccurrenceOrders pairNormalDomain) **
   selectedWord best = pairNormalIDs)
pairLeastFromAudit permits accepted = leastFromAuditedWord pairEdge pairRank pairLabel (r213PairCut 0) Refl permits
  pairNormalDomain pairNormalIDs licensedPairPlanWord (numberSlotsDistinct 0 (length pairNormalSlots))
  licensedPairPermutation licensedPairPrefixAudit accepted

private
0 entryAtActualYield : {0 cut : PairState} -> {0 actor : Nat} ->
  ParentRegistrationYield r174ProvisionProtocol pairNames actor providerComponent cut -> CatalogEntry r174ProvisionProtocol providerComponent
entryAtActualYield yield = MkCatalogEntry (yieldTag yield) (catalogYieldsComponent yield)

public export
0 pairSlotCatalogue : WordCatalogEntries r174ProvisionProtocol (map slotAction pairNormalSlots)
pairSlotCatalogue = ((), ((), ((), ((), ((), ((), ((), ((), ((), ((), ((), ((), (child1, (child5, ((), ((), ((), ((), ()))))))))))))))))))
  where
    0 child1 : List (CatalogEntry r174ProvisionProtocol providerComponent)
    child1 = [entryAtActualYield (r213YieldAt 0 (r213PairCut 11) Refl)]
    0 child5 : List (CatalogEntry r174ProvisionProtocol providerComponent)
    child5 = [entryAtActualYield (r213YieldAt 4 (r213PairCut 3) Refl)]

public export
0 pairConcretePermit : (id : Nat) -> ActionCatalogEntries r174ProvisionProtocol (pairLabel id)
pairConcretePermit = catalogueAtID r174ProvisionProtocol pairNormalFirst pairNormalRest pairSlotCatalogue

||| Only this one known native schedule is submitted to the verifier.
export
0 pairAttemptAccepted : isJust (pairCheck pairConcretePermit pairNormalIDs) = True
pairAttemptAccepted = licensedCandidateAccepts pairNames pairKeys r174ProvisionProtocol Refl pairEdge pairLabel
  pairConcretePermit pairNormalIDs licensedPairChronology licensedPairPlanWord licensedPairPlanTotal Refl Refl licensedPairPlanSafe
  (licensedPairPlanTags _ ((), ((), ((), ((), ((), ((), ((), ((), ((), (Here, ((), ((), ((), ((), (Here, ((), ((), ((), ())))))))))))))))))))

public export
0 pairConcreteWitness : PairLicensed pairNormalIDs
pairConcreteWitness = MkLicensedGuardWord
  (MkGuardCheckedWord licensedPairChronology
    (MkCanonicalWordRun (MkCertifiedActionTrace (r213PairCut 18) (licensedTrace licensedPairNormalPlan) licensedPairPlanTotal)
      licensedPairPlanWord) Refl Refl)
  licensedPairPlanSafe licensedPairPlanDiscipline

public export
0 PairLeast : Type
PairLeast = LeastCheckedWord pairRank PairLicensed (pairCheck pairConcretePermit) (allOccurrenceOrders pairNormalDomain)

export
0 pairConcreteLeast : (best : PairLeast ** exact : selectedWord best = pairNormalIDs **
  replace {p = PairLicensed} exact (selectedWitness best) = pairConcreteWitness)
pairConcreteLeast = keepAuditedWitness pairNormalIDs pairConcreteWitness (pairLeastFromAudit pairConcretePermit pairAttemptAccepted)

public export
0 PairSelected : Type
PairSelected = SelectedFromGuardSlots Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys r174ProvisionProtocol
  (r213PairCut 0) pairNormalFirst pairNormalRest Refl pairSlotCatalogue

private
0 rotatedControls : Reorders [8,9,10,11] [10,11,8,9]
rotatedControls = InsertReorder (InsertReorder (InsertReorder (InsertReorder EmptyReorder OccurrenceFirst) OccurrenceFirst)
  (OccurrenceLater (OccurrenceLater OccurrenceFirst))) (OccurrenceLater (OccurrenceLater OccurrenceFirst))

private
0 checkedRootOrder : (word : List Nat) -> word = pairNormalIDs ->
  chainSlots RootChain pairNormalSlots pairNormalDomain = chainSlots RootChain pairNormalSlots word
checkedRootOrder _ Refl = licensedPairRootSlots

private
0 checkedControlCover : (word : List Nat) -> word = pairNormalIDs ->
  SameVertices (chainSlots A9Chain pairNormalSlots pairNormalDomain) (chainSlots A9Chain pairNormalSlots word)
checkedControlCover _ Refl = reordersSameVertices rotatedControls

export
0 pairCheckedSelection : (best : PairLeast) -> selectedWord best = pairNormalIDs -> PairSelected
pairCheckedSelection best exact = MkSelectedFromGuardSlots best
  (checkedRootOrder (selectedWord best) exact) (checkedControlCover (selectedWord best) exact)

public export
0 pairExplicitExecution : CertifiedActionTrace Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 0)
pairExplicitExecution = wordExecution (checkedWordRun (nativeGuardWord pairConcreteWitness))

private
0 witnessExecution : {word : List Nat} -> PairLicensed word ->
  CertifiedActionTrace Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 0)
witnessExecution picked = wordExecution (checkedWordRun (nativeGuardWord picked))

private
0 ignoreIdIndex : {actual, expected : List Nat} -> (equal : actual = expected) -> (witness : PairLicensed actual) ->
  witnessExecution witness = witnessExecution (replace {p = PairLicensed} equal witness)
ignoreIdIndex Refl _ = Refl

export
0 pairSelectionExecution : (best : PairLeast) -> (exact : selectedWord best = pairNormalIDs) ->
  replace {p = PairLicensed} exact (selectedWitness best) = pairConcreteWitness ->
  selectedNativeTape (pairCheckedSelection best exact) = pairExplicitExecution
pairSelectionExecution best exact same = trans (ignoreIdIndex exact (selectedWitness best)) (cong witnessExecution same)

export
0 pairSelectionIDs : (best : PairLeast) -> (exact : selectedWord best = pairNormalIDs) ->
  selectedWord (selectedFromSlots (pairCheckedSelection best exact)) = pairNormalIDs
pairSelectionIDs best exact = exact

public export
0 pairSelectedIDs : {slots : List PairSlot} ->
  CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots -> List Nat
pairSelectedIDs (CommonEmptyWord _ _) = []
pairSelectedIDs (CommonNonemptyWord found) = selectedWord (selectedFromSlots found)

private
0 ChoiceFor : List PairSlot -> List Nat -> CertifiedActionTrace Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 0) -> Type
ChoiceFor slots ids tape = (checked : CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots **
  (pairSelectedIDs checked = ids, checkedCommonExecution checked = tape))

private
0 keepChoiceReadback : (first : PairSlot) -> (rest : List PairSlot) ->
  (0 empty : bindings (registry (r213PairCut 0)) = []) -> (0 catalogue : WordCatalogEntries r174ProvisionProtocol (map slotAction (first :: rest))) ->
  (picked : SelectedFromGuardSlots Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys r174ProvisionProtocol
    (r213PairCut 0) first rest empty catalogue) -> (ids : List Nat) ->
  (tape : CertifiedActionTrace Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 0)) ->
  selectedWord (selectedFromSlots picked) = ids -> selectedNativeTape picked = tape -> ChoiceFor (first :: rest) ids tape
keepChoiceReadback first rest empty catalogue picked ids tape exact reached =
  (CommonNonemptyWord {first} {rest} {empty} {catalogue} picked ** (exact, reached))

private
0 PairClosedChoice : Type
PairClosedChoice = ChoiceFor pairNormalSlots pairNormalIDs pairExplicitExecution

private
0 pairClosedChoice : PairClosedChoice
pairClosedChoice = withAuditedChoice {rank = pairRank} {valid = PairLicensed} {check = pairCheck pairConcretePermit}
  {attempts = allOccurrenceOrders pairNormalDomain} {word = pairNormalIDs} {witness = pairConcreteWitness}
  pairConcreteLeast choose
  where
    0 choose : (best : PairLeast) -> (exact : selectedWord best = pairNormalIDs) ->
      replace {p = PairLicensed} exact (selectedWitness best) = pairConcreteWitness -> PairClosedChoice
    choose best exact same = keepChoiceReadback pairNormalFirst pairNormalRest Refl pairSlotCatalogue (pairCheckedSelection best exact)
      pairNormalIDs pairExplicitExecution (pairSelectionIDs best exact) (pairSelectionExecution best exact same)

||| Make the already-certified winning word available directly to the
||| general native sealer; no unfolding of the large least-word type needed.
export
0 licensedPairCommonSelection : CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) pairNormalSlots
licensedPairCommonSelection = fst pairClosedChoice

export
0 licensedPairCommonSelectionIDs : pairSelectedIDs licensedPairCommonSelection = pairNormalIDs
licensedPairCommonSelectionIDs = fst (snd pairClosedChoice)

export
0 licensedPairCommonSelectionTape : checkedCommonExecution licensedPairCommonSelection = pairExplicitExecution
licensedPairCommonSelectionTape = snd (snd pairClosedChoice)

export
0 pairApprovedNormalWord : WordTagsApproved r174ProvisionProtocol licensedPairPlanWord
  (readWordCatalog {protocol = r174ProvisionProtocol} pairLabel pairConcretePermit pairNormalIDs)
pairApprovedNormalWord = licensedPairPlanTags _
  ((), ((), ((), ((), ((), ((), ((), ((), ((), (Here, ((), ((), ((), ((), (Here, ((), ((), ((), ()))))))))))))))))))

export
0 pairApprovedABSeedWord : WordTagsApproved r174ProvisionProtocol licensedABSeedWord
  (readWordCatalog pairLabel pairConcretePermit pairABSeedIDs)
pairApprovedABSeedWord = licensedABSeedTags (readWordCatalog pairLabel pairConcretePermit pairABSeedIDs)
  ((), (), (), Here, (), (), (), (), (), (), (), Here, (), (), (), (), (), (), ())
