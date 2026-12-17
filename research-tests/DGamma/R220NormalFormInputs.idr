module DGamma.R220NormalFormInputs

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeReplayFromTrace
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R214PairRuntime
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220PairUnique
import DGamma.R221PairReadBA
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

private
0 assemblePairInputs : {0 start, endL, endR : PairState} ->
  (left : Transitions start endL) -> (right : Transitions start endR) ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) ->
  AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys left ->
  RegistrationDiscipline r174ProvisionProtocol pairNames left ->
  (AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys right,
   RegistrationDiscipline r174ProvisionProtocol pairNames right,
   RegistrationProvenance r174ProvisionProtocol pairNames right) ->
  (registryWellFormed @{pairNames} @{pairKeys} start = True, bindings (registry start) = [],
   registryWellFormed @{pairNames} @{pairKeys} endL = True, quiet @{pairNames} @{pairKeys} endL = True, noFailedFibers endL = True,
   registryWellFormed @{pairNames} @{pairKeys} endR = True, quiet @{pairNames} @{pairKeys} endR = True, noFailedFibers endR = True,
   TraceComponentsTotal pairNames pairKeys left, TraceComponentsTotal pairNames pairKeys right) ->
  TraceIndependent Nat ToyKey ToyRuntime String ToyValue pairKeys left ->
  TraceIndependent Nat ToyKey ToyRuntime String ToyValue pairKeys right ->
  UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys left ->
  UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys right ->
  GeneratedOrchestrationPaired Nat ToyKey ToyRuntime String ToyValue pairNames left right (generatedGenerationBijection inputs) ->
  NativeEpisodeInputs r174ProvisionProtocol inputs
assemblePairInputs left right inputs alignedL disciplineL (alignedR, disciplineR, _)
    (wf, empty, _, quietL, goodL, _, quietR, goodR, totalL, totalR) independentL independentR uniqueL uniqueR a9 =
  MkNativeEpisodeInputs
    (nativeReplayFromTrace pairNames pairKeys r174ProvisionProtocol left
      alignedL disciplineL wf empty quietL goodL totalL independentL)
    (nativeReplayFromTrace pairNames pairKeys r174ProvisionProtocol right
      alignedR disciplineR wf empty quietR goodR totalR independentR)
    uniqueL uniqueR a9

||| Use the same native hypotheses as licensedPairLeafPrunedConfluence.
||| The generated-control evidence pairs occurrences at their current birth
||| stamps; their physically reversed order is not upgraded to strict A9.
export
0 licensedPairNormalFormInputs : NativeEpisodeInputs r174ProvisionProtocol pairInputs
licensedPairNormalFormInputs = assemblePairInputs pairAB pairBA pairInputs
  (licensedAlignment r213PairPlan) r213PairDiscipline r220ReachedDiscipline r220ReachedHealth
  r214PairIndependent r221BAIndependent pairUniqueAB pairUniqueBA pairControls

||| The original AB support scan supplies the stable tie word of the two
||| equally ranked registrars; their activation chronology is not imposed.
export
0 licensedPairSupportOrder :
  (supportSet @{pairNames} @{pairKeys} (r213PairCut 18) = [4, 0],
   supportSet @{pairNames} @{pairKeys} (fst r220BAPlan) = [4, 0])
licensedPairSupportOrder = (Refl, Refl)
