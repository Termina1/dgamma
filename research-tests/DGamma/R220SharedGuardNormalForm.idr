module DGamma.R220SharedGuardNormalForm

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5CanonicalSelectedMetadata
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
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
import DGamma.Section3Example
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 PairNativeCandidate : Type
PairNativeCandidate = NativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) pairNormalSlots

export
0 pairCheckedWord : PairSelected -> CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) pairNormalSlots
pairCheckedWord picked = CommonNonemptyWord {empty = Refl} {catalogue = pairSlotCatalogue} picked

private
0 sealAt : (slots : List PairSlot) -> commonGuardSlots pairNames pairSharedRoster = slots ->
  CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots ->
  NativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots
sealAt slots rosterExact picked = certifyFoundCommon {name = Nat} {key = ToyKey} {world = ToyRuntime} {error = String} {value = ToyValue}
  pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) {endL = r213PairCut 18} {endR = fst r220BAPlan}
  {left = pairAB} {right = pairBA} {inputs = pairInputs}
  pairSharedRoster licensedPairNormalFormInputs slots rosterExact picked

||| The actual R214/R220 pair admits one deterministic, independent,
||| closing-free checked word. Its known minimum is sealed without running
||| the exhaustive permutation search.
export
0 licensedPairSharedNormalForm : PairNativeCandidate
licensedPairSharedNormalForm = sealAt pairNormalSlots pairSharedAlphabet licensedPairCommonSelection
