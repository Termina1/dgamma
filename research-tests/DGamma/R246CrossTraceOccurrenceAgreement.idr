module DGamma.R246CrossTraceOccurrenceAgreement

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R245ReplayCutFactorization
import DGamma.R246OperationalFinite
import Decidable.Equality

%default total
%unbound_implicits off

||| On a supplied, already realized permutation, the independent flat
||| consumer returns exactly the action and generated-registration origins
||| of CrossTrace's frozen operational consumer. No selector is invoked.
public export
0 r246CrossTraceOccurrenceAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {certificate : CertifiedActorPermutation name sourceOrder targetOrder} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  (operational : OperationalActorPermutation name key world error value protocol nameEq keyEq certificate source blocks premises target) ->
  ({action : Action name key value world error} -> (hit : LocatedActionOccurrence action target) ->
      replayActionOrigin (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite operational)) hit =
        replayActionOrigin (operationalPermutationOccurrenceCorrespondence operational) hit,
   {child, parent : name} -> {component : Component key value world error} ->
     (birth : LocatedGeneratedRegistration child parent component target) ->
       replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite operational)) birth =
         replayGeneratedRegistrationOrigin (operationalPermutationOccurrenceCorrespondence operational) birth)
r246CrossTraceOccurrenceAgreement (OperationalActorDone _ _) = (\_ => Refl, \_ => Refl)
r246CrossTraceOccurrenceAgreement (OperationalActorStep _ _ _ _ _ step rest) =
  case r245ReplayCutFactorization (wholeBlockFiniteDerivation (blockSwapWholeDerivation step)) (r246OperationalFinite rest) of
    (_, _, actions, registrations) => case r246CrossTraceOccurrenceAgreement rest of
      (restActions, restRegistrations) =>
        (\hit => trans (actions hit) (cong (replayActionOrigin (blockSwapOccurrenceCorrespondence step)) (restActions hit)),
         \birth => trans (registrations birth)
           (cong (replayGeneratedRegistrationOrigin (blockSwapOccurrenceCorrespondence step)) (restRegistrations birth)))
