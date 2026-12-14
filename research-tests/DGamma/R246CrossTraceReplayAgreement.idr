module DGamma.R246CrossTraceReplayAgreement

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R245ReplayCutFactorization
import DGamma.R246OperationalFinite
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently compare the migrated effect-generator and iterator-stage
||| reads with the native fold of the frozen operational consumer. This
||| does not identify their dependent proof records or final states.
public export
0 r246CrossTraceReplayAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {certificate : CertifiedActorPermutation name sourceOrder targetOrder} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  (operational : OperationalActorPermutation name key world error value protocol nameEq keyEq certificate source blocks premises target) ->
  ((actor : name) -> (generator : TraceEffectGenerator name key world error value actor target) ->
      replayGeneratorOrigin (finiteDerivationReplayCorrespondence (r246OperationalFinite operational)) actor generator =
        replayGeneratorOrigin (operationalPermutationReplayCorrespondence operational) actor generator,
   (actor : name) -> (stage : IteratorStage name key world error value actor target) ->
       replayIteratorStageOrigin (finiteDerivationReplayCorrespondence (r246OperationalFinite operational)) actor stage =
         replayIteratorStageOrigin (operationalPermutationReplayCorrespondence operational) actor stage)
r246CrossTraceReplayAgreement (OperationalActorDone _ _) = (\_, _ => Refl, \_, _ => Refl)
r246CrossTraceReplayAgreement (OperationalActorStep _ _ _ _ _ step rest) =
  case r245ReplayCutFactorization (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)) (r246OperationalFinite rest) of
    (generators, stages, _, _) => case r246CrossTraceReplayAgreement rest of
      (restGenerators, restStages) =>
        (\actor, generator => trans (generators actor generator)
          (cong (replayGeneratorOrigin (blockSwapReplayCorrespondence step) actor) (restGenerators actor generator)),
         \actor, stage => trans (stages actor stage)
           (cong (replayIteratorStageOrigin (blockSwapReplayCorrespondence step) actor) (restStages actor stage)))
