module DGamma.R246CrossTraceGenerationAgreement

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246GenerationCutFactorization
import DGamma.R246OperationalFinite
import Decidable.Equality

%default total
%unbound_implicits off

||| The replacement finite consumer agrees with CrossTrace on both
||| directions of its generation map for every supplied realized replay.
||| This is a migration law, not an assertion that the replay exists.
public export
0 r246CrossTraceGenerationAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {certificate : CertifiedActorPermutation name sourceOrder targetOrder} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  (operational : OperationalActorPermutation name key world error value protocol nameEq keyEq certificate source blocks premises target) ->
  ((stamp : RegistrationGeneration name) ->
    generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite operational))) stamp =
      generationForward (replayGenerationRenaming (operationalPermutationOccurrenceCorrespondence operational)) stamp,
   (stamp : RegistrationGeneration name) ->
    generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite operational))) stamp =
      generationBackward (replayGenerationRenaming (operationalPermutationOccurrenceCorrespondence operational)) stamp)
r246CrossTraceGenerationAgreement (OperationalActorDone _ _) = (\_ => Refl, \_ => Refl)
r246CrossTraceGenerationAgreement (OperationalActorStep _ _ _ _ _ step rest) =
  case r246GenerationCutFactorization (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)) (r246OperationalFinite rest) of
    (forward, backward) => case r246CrossTraceGenerationAgreement rest of
      (restForward, restBackward) =>
        (\stamp => trans (forward stamp)
          (restForward (generationForward (replayGenerationRenaming (blockSwapOccurrenceCorrespondence step)) stamp)),
         \stamp => trans (backward stamp)
          (cong (generationBackward (replayGenerationRenaming (blockSwapOccurrenceCorrespondence step))) (restBackward stamp)))
