module DGamma.CP5NativeConfluenceNonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R70ClosingForestProtocol
import DGamma.CP5NativeConfluence
import DGamma.CP5NativeConfluenceReorderedTape
import DGamma.CP5NativeConfluenceReorderedDiscipline
import DGamma.CP5NativeConfluenceReorderedInputs
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 healthy : (side : Bool) ->
  (quiet @{forestNames} @{forestKeys} (reorderedFinal side) = True,
   noFailedFibers (reorderedFinal side) = True)
healthy False = (Refl, Refl)
healthy True = (Refl, Refl)

||| The theorem computes the two withdrawal lists. Hide those indices
||| existentially while keeping the actual pruning certificates, rather
||| than normalizing the deletion algorithm during example elaboration.
public export
0 PrunedComparison : ForestState -> ForestState -> NameBijection Nat -> Type
PrunedComparison leftEnd rightEnd rho =
  (withdrawnL : List Nat ** withdrawnR : List Nat **
   prunedL : PrunedRegistry Nat Void Unit Void (const Unit) forestNames withdrawnL withdrawnL (registry leftEnd) **
   prunedR : PrunedRegistry Nat Void Unit Void (const Unit) forestNames withdrawnR withdrawnR (registry rightEnd) **
   (SystemEquivalentByRenaming Nat Void Unit Void (const Unit) forestNames forestKeys rho
      (MkSystemState (worldState leftEnd) (prunedRegistry prunedL))
      (MkSystemState (worldState rightEnd) (prunedRegistry prunedR)),
    L3R64MappedProjectedCut rho (projectEffectState @{forestNames} leftEnd)
      (projectEffectState @{forestNames} rightEnd)))

0 compareOriginals : {leftEnd, rightEnd : ForestState} ->
  (left : Transitions forestEmpty leftEnd) -> (right : Transitions forestEmpty rightEnd) ->
  (0 alignedL : AlignedTransitions Nat Void Unit Void (const Unit) forestNames forestKeys left) ->
  (0 alignedR : AlignedTransitions Nat Void Unit Void (const Unit) forestNames forestKeys right) ->
  (0 disciplineL : RegistrationDiscipline forestProtocol forestNames left) ->
  (0 disciplineR : RegistrationDiscipline forestProtocol forestNames right) ->
  (0 quietL : quiet @{forestNames} @{forestKeys} leftEnd = True) ->
  (0 quietR : quiet @{forestNames} @{forestKeys} rightEnd = True) ->
  (0 goodL : noFailedFibers leftEnd = True) -> (0 goodR : noFailedFibers rightEnd = True) ->
  (0 totalL : TraceComponentsTotal forestNames forestKeys left) ->
  (0 totalR : TraceComponentsTotal forestNames forestKeys right) ->
  (0 independentL : TraceIndependent Nat Void Unit Void (const Unit) forestKeys left) ->
  (0 independentR : TraceIndependent Nat Void Unit Void (const Unit) forestKeys right) ->
  (inputs : SameOrchestrationModuloGenerated forestNames forestKeys left right) ->
  (0 uniqueL : UniqueRawNameInsertions Nat Void Unit Void (const Unit) forestNames forestKeys left) ->
  (0 uniqueR : UniqueRawNameInsertions Nat Void Unit Void (const Unit) forestNames forestKeys right) ->
  (0 a9 : GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) forestNames left right
    (generatedGenerationBijection inputs)) ->
  PrunedComparison leftEnd rightEnd (currentNameBijection (endpointRenaming inputs))
compareOriginals left right alignedL alignedR disciplineL disciplineR quietL quietR goodL goodR
    totalL totalR independentL independentR inputs uniqueL uniqueR a9 =
  case nativeTheorem73Part2LeafPrunedOriginalsStrict forestNames forestKeys forestProtocol left right
    alignedL alignedR disciplineL disciplineR Refl Refl quietL quietR goodL goodR totalL totalR
    independentL independentR inputs uniqueL uniqueR a9 of
      (prunedL ** prunedR ** observations) => (_ ** _ ** prunedL ** prunedR ** observations)

||| Direct instance of native Thm. 73(2) on the opposite orders certified
||| by reorderedInversion. Extract both observations under the accepted
||| name map: renamed controls/coeffects after actual Lemma-57 leaf pruning,
||| and original exact ambient/ordered-table agreement.
export
0 reorderedLeafPrunedConfluence : PrunedComparison (reorderedFinal False) (reorderedFinal True)
  (currentNameBijection (endpointRenaming reorderedInputs))
reorderedLeafPrunedConfluence =
  case l3r7CheckedWordCapital (reorderedLabels False) of
    (alignedL, totalL) => case l3r7CheckedWordCapital (reorderedLabels True) of
      (alignedR, totalR) => case (healthy False, healthy True) of
        ((quietL, goodL), (quietR, goodR)) => compareOriginals
          (reorderedTrace False) (reorderedTrace True)
          alignedL alignedR (reorderedDiscipline False) (reorderedDiscipline True)
          quietL quietR goodL goodR totalL totalR
          (reorderedIndependent False) (reorderedIndependent True) reorderedInputs
          (reorderedUnique False) (reorderedUnique True) reorderedA9
