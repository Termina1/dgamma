module DGamma.R220ExactPart1NonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220ExactGuardNonVacuity
import DGamma.R220NormalFormSelection
import DGamma.R220NormalFormTape
import DGamma.R220NormalFormWord
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

0 retainFixtureComparison : (best : PairLeast) -> selectedWord best = pairNormalIDs ->
  EffectStateRelated pairKeys (projectEffectState @{pairNames} (r213PairCut 18))
      (projectEffectState @{pairNames} (certifiedFinal (reachedSelectionExecution (selectedWitness best)))) -> PairExactMinimum
retainFixtureComparison best exact cut = (best ** (exact, cut,
  changeLeftExactObservation cut licensedPairExactOriginalEffects))

0 observeExactWinner : (best : PairLeast) ->
  (ids : NativeCandidateIDs pairNames pairKeys (licensedTrace licensedPairNormalPlan)
    (certifiedTrace (reachedSelectionExecution (selectedWitness best)))) ->
  cursorWordSafe (physicalWordL ids) = True -> cursorWordSafe (physicalWordR ids) = True ->
  selectedWord best = pairNormalIDs -> PairExactMinimum
observeExactWinner best ids safeL safeR exact = retainFixtureComparison best exact (compareFixtureSelected
  (certifiedFinal (reachedSelectionExecution (selectedWitness best)) ** certifiedTrace (reachedSelectionExecution (selectedWitness best)))
  ids safeL safeR (quietResult (nativeGuardWord (selectedWitness best))) (exactFixtureTapeReadback (selectedWitness best) exact))

0 readExactWinner : (0 empty : bindings (registry (r213PairCut 0)) = []) -> empty = Refl ->
  (best : LeastCheckedWord pairRank PairLicensed
    (checkLicensedGuardCandidate pairNames pairKeys r174ProvisionProtocol (r213PairCut 0) empty pairEdge pairLabel pairConcretePermit)
    (allOccurrenceOrders pairNormalDomain) **
  ids : NativeCandidateIDs pairNames pairKeys (licensedTrace licensedPairNormalPlan)
    (certifiedTrace (reachedSelectionExecution (selectedWitness best))) **
  (cursorWordSafe (physicalWordL ids) = True, cursorWordSafe (physicalWordR ids) = True)) -> PairExactMinimum
readExactWinner _ Refl (best ** ids ** (safeL, safeR)) = case pairLeastFromAudit pairConcretePermit pairAttemptAccepted of
  (audited ** exact) => observeExactWinner best ids safeL safeR (trans (leastCheckedIDsUnique best audited) exact)

||| The actual licensed winner preserves the exact effects of both R214
||| and R220. The finite audit compares IDs, and native determinism reads
||| back the winner without evaluating search or using phase-1 confluence.
export
0 licensedPairExactSelectedEffects : PairExactMinimum
licensedPairExactSelectedEffects = readExactWinner (seedEmptyOrigin pairExactSeed) pairExactSeedEmpty (normalizeReachedLicensedSeed pairExactSeed)
