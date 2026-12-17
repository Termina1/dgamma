module DGamma.R220ReachedSelectedNonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster

import DGamma.CP5ExactLicensedSearch
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedLicensedEndpoint
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220NormalFormSelection
import DGamma.R220NormalFormTape
import DGamma.R220NormalFormWord
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220ReachedPrintedInputs
import DGamma.Section3Example
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal R214 source as the closing-free seed, not the already
||| normalized candidate or a supplied exact model of that candidate.
export
0 reachedABSeed : ReachedLicensedSeed pairNames pairKeys r174ProvisionProtocol
  pairAB pairEdge pairRank pairLabel pairConcretePermit pairNormalDomain
reachedABSeed = MkReachedLicensedSeed (numberSlotsDistinct 0 (length pairNormalSlots)) Refl pairABSeedIDs
  licensedABSeedPermutation licensedABSeedChronology licensedABSeedWord
  (reachedTotal (physicalLeft reachedPairInputs)) (reachedQuiet (physicalLeft reachedPairInputs))
  (reachedHealthy (physicalLeft reachedPairInputs)) licensedABSeedSafe pairApprovedABSeedWord
