module DGamma.R245ReplayCutFactorization

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor both operational maps and physical-origin maps at the exact
||| intermediate trace of a finite append. The equalities are pointwise on
||| final occurrences, generators and stages; no function extensionality,
||| endpoint equality, or replacement correspondence is assumed.
public export
0 r245ReplayCutFactorization :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, middleEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {middle : Transitions initial middleEnd} -> {target : Transitions initial targetEnd} ->
  (first : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source middle) ->
  (second : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq middle target) ->
  ((actor : name) -> (generator : TraceEffectGenerator name key world error value actor target) ->
     replayGeneratorOrigin (finiteDerivationReplayCorrespondence (o19AppendFinite first second)) actor generator =
       replayGeneratorOrigin (finiteDerivationReplayCorrespondence first) actor
         (replayGeneratorOrigin (finiteDerivationReplayCorrespondence second) actor generator),
   (actor : name) -> (stage : IteratorStage name key world error value actor target) ->
     replayIteratorStageOrigin (finiteDerivationReplayCorrespondence (o19AppendFinite first second)) actor stage =
       replayIteratorStageOrigin (finiteDerivationReplayCorrespondence first) actor
         (replayIteratorStageOrigin (finiteDerivationReplayCorrespondence second) actor stage),
   {action : Action name key value world error} -> (occurrence : LocatedActionOccurrence action target) ->
     replayActionOrigin (finiteDerivationOccurrenceCorrespondence (o19AppendFinite first second)) occurrence =
       replayActionOrigin (finiteDerivationOccurrenceCorrespondence first)
         (replayActionOrigin (finiteDerivationOccurrenceCorrespondence second) occurrence),
   {child, parent : name} -> {component : Component key value world error} ->
     (occurrence : LocatedGeneratedRegistration child parent component target) ->
     replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence (o19AppendFinite first second)) occurrence =
       replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence first)
         (replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence second) occurrence))
r245ReplayCutFactorization FiniteAdjacentSwapDone second =
  (\_, _ => Refl, \_, _ => Refl, \_ => Refl, \_ => Refl)
r245ReplayCutFactorization (FiniteAdjacentSwapStep _ _ _ _ _ _ _ node _ rest) second =
  case r245ReplayCutFactorization rest second of
    (generators, stages, actions, registrations) =>
      (\actor, generator => cong (replayGeneratorOrigin (swappedReplayCorrespondence node) actor) (generators actor generator),
       \actor, stage => cong (replayIteratorStageOrigin (swappedReplayCorrespondence node) actor) (stages actor stage),
       \occurrence => cong (replayActionOrigin (swappedOccurrenceCorrespondence node)) (actions occurrence),
       \occurrence => cong (replayGeneratedRegistrationOrigin (swappedOccurrenceCorrespondence node)) (registrations occurrence))
