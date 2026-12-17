module DGamma.R220ReachedPrintedInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Core
import DGamma.CP5PrintedDef60
import DGamma.CP5PrintedSimeq
import DGamma.CP5ReachedKeywiseEffects
import DGamma.CP5VestigialPruning
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedPrintedPremises
import DGamma.CP5Theorem73Reached
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R214PairRuntime
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220PairUnique
import DGamma.R220PrintedIndependence
import DGamma.R220PrintedIterator
import DGamma.R220PrintedNonVacuity
import DGamma.R220TrivialAmbientNonVacuity
import DGamma.R221PairReadBA
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

export
0 reachedPairInputs : ReachedEpisodeInputs r174ProvisionProtocol pairInputs
reachedPairInputs = case r220ReachedHealth of
  (wf, empty, _, quietAB, goodAB, _, quietBA, goodBA, totalAB, totalBA) =>
    case r220ReachedDiscipline of
      (alignBA, disciplineBA, _) => MkReachedEpisodeInputs
        (MkReachedTapeData (licensedAlignment r213PairPlan) r213PairDiscipline wf empty quietAB goodAB totalAB
          pairABNoAmbientWrites pairUniqueAB)
        (MkReachedTapeData alignBA disciplineBA wf empty quietBA goodBA totalBA pairBANoAmbientWrites pairUniqueBA)
        pairControls

-- The generic wrapper is interpretation-relative. This adapter supplies
-- split callbacks, not the registering maps of Def. 47.
0 printedPairTape : {first, last : PairState} -> {tape : Transitions first last} ->
  PairSeedCoverage tape ->
  PrintedPairwise Nat PairPrintedState PairStage PairComponent
    pairPrintedSimeq exactEquality (PairSeedFamily tape) pairSplitStep ->
  PrintedTapeIndependent pairNames pairKeys (\_ => exactEquality) tape
printedPairTape {tape} coverage independence =
  MkPrintedTapeIndependent PairStage stageComponent (PairSeedFamily tape) exactEquality pairSplitStep
    (MkPrintedBirthFamily (\_, _, recorded => snd recorded) coverage) independence

export
0 reachedABSplitCallbacks : PrintedTapeIndependent pairNames pairKeys (\_ => exactEquality) pairAB
reachedABSplitCallbacks = printedPairTape pairABSeedCoverage pairABSplitCallbackIndependent

export
0 reachedBASplitCallbacks : PrintedTapeIndependent pairNames pairKeys (\_ => exactEquality) pairBA
reachedBASplitCallbacks = printedPairTape pairBASeedCoverage pairBASplitCallbackIndependent
