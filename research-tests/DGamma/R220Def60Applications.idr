module DGamma.R220Def60Applications

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5PrintedDef60
import DGamma.CP5TrivialAmbient
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220NormalFormInputs
import DGamma.R220OrderFreeInputs
import DGamma.R220OrderFreeNonVacuity
import DGamma.R220PairInputCorrespondence
import DGamma.R220Part1NonVacuity
import DGamma.R220PrintedIndependence
import DGamma.R220PrintedIterator
import DGamma.R220PrintedNonVacuity
import DGamma.R220TrivialAmbientNonVacuity
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

||| On this exact pair, the paper premises and both native results inhabit
||| the same example. The phase-1 applications still use the independently
||| established native replay capital; this is not a Def. 60 bridge.
export
0 licensedPairWithPrintedDef60 :
  (TraceNoAmbientWrites pairAB,
   TraceNoAmbientWrites pairBA,
   PrintedPairwise Nat PairPrintedState PairStage PairComponent
     pairPrintedSimeq exactEquality (PairSeedFamily pairAB) pairPrintedStep,
   PrintedPairwise Nat PairPrintedState PairStage PairComponent
     pairPrintedSimeq exactEquality (PairSeedFamily pairBA) pairPrintedStep,
   PairCanonicalForm pairInputs licensedPairNormalFormInputs,
   PairPrunedComparison (r213PairCut 18) (fst r220BAPlan)
     (currentNameBijection (endpointRenaming pairInputs)))
licensedPairWithPrintedDef60 =
  (pairABNoAmbientWrites, pairBANoAmbientWrites,
   pairABPrintedIndependent, pairBAPrintedIndependent,
   licensedPairCanonicalForm, licensedPairLeafPrunedConfluence)
