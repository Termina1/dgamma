module DGamma.R220OrderFreeNonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5NativeConfluence
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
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

||| Keep the theorem-selected withdrawal lists and their pruning certificates
||| without requiring the elaborator to evaluate deletion on eighteen edges.
public export
0 PairPrunedComparison : PairState -> PairState -> NameBijection Nat -> Type
PairPrunedComparison leftEnd rightEnd rho =
  (withdrawnL : List Nat ** withdrawnR : List Nat **
   prunedL : PrunedRegistry Nat ToyKey ToyRuntime String ToyValue pairNames
     withdrawnL withdrawnL (registry leftEnd) **
   prunedR : PrunedRegistry Nat ToyKey ToyRuntime String ToyValue pairNames
     withdrawnR withdrawnR (registry rightEnd) **
   (SystemEquivalentByRenaming Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys rho
      (MkSystemState (worldState leftEnd) (prunedRegistry prunedL))
      (MkSystemState (worldState rightEnd) (prunedRegistry prunedR)),
    L3R64MappedProjectedCut rho (projectEffectState @{pairNames} leftEnd)
      (projectEffectState @{pairNames} rightEnd)))

0 compareOriginals : {leftEnd, rightEnd : PairState} ->
  (left : Transitions (r213PairCut 0) leftEnd) -> (right : Transitions (r213PairCut 0) rightEnd) ->
  (0 alignedL : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys left) ->
  (0 alignedR : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys right) ->
  (0 disciplineL : RegistrationDiscipline r174ProvisionProtocol pairNames left) ->
  (0 disciplineR : RegistrationDiscipline r174ProvisionProtocol pairNames right) ->
  (0 wf : registryWellFormed @{pairNames} @{pairKeys} (r213PairCut 0) = True) ->
  (0 empty : bindings (registry (r213PairCut 0)) = []) ->
  (0 quietL : quiet @{pairNames} @{pairKeys} leftEnd = True) ->
  (0 quietR : quiet @{pairNames} @{pairKeys} rightEnd = True) ->
  (0 goodL : noFailedFibers leftEnd = True) -> (0 goodR : noFailedFibers rightEnd = True) ->
  (0 totalL : TraceComponentsTotal pairNames pairKeys left) ->
  (0 totalR : TraceComponentsTotal pairNames pairKeys right) ->
  (0 independentL : TraceIndependent Nat ToyKey ToyRuntime String ToyValue pairKeys left) ->
  (0 independentR : TraceIndependent Nat ToyKey ToyRuntime String ToyValue pairKeys right) ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) ->
  (0 uniqueL : UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys left) ->
  (0 uniqueR : UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys right) ->
  (0 a9 : GeneratedOrchestrationPaired Nat ToyKey ToyRuntime String ToyValue pairNames left right
    (generatedGenerationBijection inputs)) ->
  PairPrunedComparison leftEnd rightEnd (currentNameBijection (endpointRenaming inputs))
compareOriginals left right alignedL alignedR disciplineL disciplineR wf empty quietL quietR goodL goodR
    totalL totalR independentL independentR inputs uniqueL uniqueR a9 =
  case nativeTheorem73Part2LeafPrunedOriginals pairNames pairKeys r174ProvisionProtocol left right
    alignedL alignedR disciplineL disciplineR wf empty quietL quietR goodL goodR totalL totalR
    independentL independentR inputs uniqueL uniqueR a9 of
      (prunedL ** prunedR ** observations) => (_ ** _ ** prunedL ** prunedR ** observations)

||| Native Theorem 73(2) on the actual R214 AB and R220 BA licensed tapes.
||| The two blocks exchange, their generated Retire/Remove words exchange
||| with them, and all eight literal external operations still match.
||| The result certifies both actual prunings, their renamed controls and
||| coeffect lookups, and exact original ambient and ordered rows.
export
0 licensedPairLeafPrunedConfluence : PairPrunedComparison (r213PairCut 18) (fst r220BAPlan)
  (currentNameBijection (endpointRenaming pairInputs))
licensedPairLeafPrunedConfluence =
  case r220ReachedHealth of
    (wf, empty, _, quietAB, goodAB, _, quietBA, goodBA, totalAB, totalBA) =>
      case r220ReachedDiscipline of
        (alignBA, disciplineBA, _) => compareOriginals pairAB pairBA
          (licensedAlignment r213PairPlan) alignBA r213PairDiscipline disciplineBA
          wf empty quietAB quietBA goodAB goodBA totalAB totalBA
          r214PairIndependent r221BAIndependent pairInputs pairUniqueAB pairUniqueBA pairControls
