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

private
0 sealAt : (slots : List PairSlot) -> commonGuardSlots pairNames pairSharedRoster = slots ->
  CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots ->
  NativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots
sealAt slots rosterExact picked = certifyFoundCommon {name = Nat} {key = ToyKey} {world = ToyRuntime} {error = String} {value = ToyValue}
  pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) {endL = r213PairCut 18} {endR = fst r220BAPlan}
  {left = pairAB} {right = pairBA} {inputs = pairInputs}
  pairSharedRoster licensedPairNormalFormInputs slots rosterExact picked

private
0 sealKeepsChoice : (slots : List PairSlot) -> (exact : commonGuardSlots pairNames pairSharedRoster = slots) ->
  (checked : CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots) ->
  checkedSelection (sealAt slots exact checked) = checked
sealKeepsChoice slots exact checked = certifiedCommonSelection {name = Nat} {key = ToyKey} {world = ToyRuntime} {error = String} {value = ToyValue}
  pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) {endL = r213PairCut 18} {endR = fst r220BAPlan}
  {left = pairAB} {right = pairBA} {inputs = pairInputs}
  pairSharedRoster licensedPairNormalFormInputs slots exact checked

public export
0 PairSealed : List PairSlot -> Type
PairSealed slots = (native : NativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots **
  (pairSelectedIDs (checkedSelection native) = pairNormalIDs,
   checkedCommonExecution (checkedSelection native) = pairExplicitExecution))

private
0 sealWithReadback : (slots : List PairSlot) -> (exact : commonGuardSlots pairNames pairSharedRoster = slots) ->
  (checked : CommonCheckedWord pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) slots) ->
  pairSelectedIDs checked = pairNormalIDs -> checkedCommonExecution checked = pairExplicitExecution -> PairSealed slots
sealWithReadback slots exact checked ids tape =
  (sealAt slots exact checked **
    (trans (cong (pairSelectedIDs {slots}) (sealKeepsChoice slots exact checked)) ids,
     trans (cong (checkedCommonExecution {slots}) (sealKeepsChoice slots exact checked)) tape))

||| The actual R214/R220 pair admits one deterministic, independent,
||| closing-free checked word. The winning IDs and actual reached tape
||| are returned together with the native sealer's full replay capital.
export
0 licensedPairNormalFormReadback : PairSealed pairNormalSlots
licensedPairNormalFormReadback = sealWithReadback pairNormalSlots pairSharedAlphabet licensedPairCommonSelection
  licensedPairCommonSelectionIDs licensedPairCommonSelectionTape

export
0 licensedPairSharedNormalForm : PairNativeCandidate
licensedPairSharedNormalForm = fst licensedPairNormalFormReadback

||| The selected tape itself has these endpoints (not only the tape used
||| to witness inhabitation of the licensed check).
export
0 licensedPairWinningEndpoints :
  (certifiedFinal (checkedCommonExecution (checkedSelection licensedPairSharedNormalForm)) = r213PairCut 18,
   certifiedFinal (checkedCommonExecution (checkedSelection licensedPairSharedNormalForm)) = fst r220BAPlan)
licensedPairWinningEndpoints = observe (checkedCommonExecution (checkedSelection licensedPairSharedNormalForm))
  (snd (snd licensedPairNormalFormReadback))
  where
    0 observe : (tape : CertifiedActionTrace Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 0)) ->
      tape = pairExplicitExecution -> (certifiedFinal tape = r213PairCut 18, certifiedFinal tape = fst r220BAPlan)
    observe tape same = (cong certifiedFinal same, trans (cong certifiedFinal same) (sym licensedPairNormalEnd))

||| The general producer also applies to the actual original pair without a
||| supplied chronology or endpoint premise. This proof application is not
||| evaluated to obtain the concrete winning word above.
export
0 licensedPairViaPart1 : (roster : CommonGuardRoster pairInputs **
  NativeCommonCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) (commonGuardSlots pairNames roster))
licensedPairViaPart1 = normalizeNativeCommonCandidate {name = Nat} {key = ToyKey} {world = ToyRuntime} {error = String} {value = ToyValue}
  pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) {endL = r213PairCut 18} {endR = fst r220BAPlan}
  pairAB pairBA pairInputs licensedPairNormalFormInputs
