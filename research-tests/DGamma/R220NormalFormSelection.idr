module DGamma.R220NormalFormSelection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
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
