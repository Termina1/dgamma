module DGamma.CP5OccurrenceSwapDiamond

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native child births belong to the registration licensing their occurrence.
||| A mixed crossing cannot exchange that birth with a step of its licensor.
public export
OccurrenceLicenseAway : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> name -> Type
OccurrenceLicenseAway action other = (child, parent : name) ->
  (component : Component key value world error) -> action = OInsert child (ChildOf parent) component ->
  Not (other = parent)

||| The additional ordering premises of the four native Lemma-71 cases.
public export
OccurrenceLicensing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  {left : Transition first middle} -> {right : Transition middle last} ->
  AdjacentSwapOrientationEvidence left right -> Type
OccurrenceLicensing (AdjacentActivationActivation left right _ _) = ()
OccurrenceLicensing (AdjacentActivationOrchestration left right _ _) =
  OccurrenceLicenseAway (transitionAction right) (actionOwner (transitionAction left))
OccurrenceLicensing (AdjacentOrchestrationActivation left right _ _) =
  OccurrenceLicenseAway (transitionAction left) (actionOwner (transitionAction right))
OccurrenceLicensing (AdjacentOrchestrationOrchestration left right _ _) =
  (leftChild, leftParent, rightChild, rightParent : name) ->
  (leftComponent, rightComponent : Component key value world error) ->
  transitionAction left = OInsert leftChild (ChildOf leftParent) leftComponent ->
  transitionAction right = OInsert rightChild (ChildOf rightParent) rightComponent ->
  (Not (leftChild = rightParent), Not (rightChild = leftParent))

private
0 orchestrationNotLifecycle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> PaperOrchestrationStep step ->
  isLifecycleAction (transitionAction step) = False
orchestrationNotLifecycle step (PaperInsertStep action) = cong isLifecycleAction action
orchestrationNotLifecycle step (PaperRetireStep action) = cong isLifecycleAction action
orchestrationNotLifecycle step (PaperRemoveStep action) = cong isLifecycleAction action

private
0 orchestrationNotRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} -> {parent : name} ->
  (step : Transition before afterState) -> PaperOrchestrationStep step ->
  Not (ParentRecoveryStep parent step)
orchestrationNotRecovery step orchestration (ParentLeaves action) =
  absurd (trans (sym (orchestrationNotLifecycle step orchestration)) (cong isLifecycleAction action))
orchestrationNotRecovery step orchestration (ParentDivertsBefore action) =
  absurd (trans (sym (orchestrationNotLifecycle step orchestration)) (cong isLifecycleAction action))
orchestrationNotRecovery step orchestration (ParentDivertsAfter action _) =
  absurd (trans (sym (orchestrationNotLifecycle step orchestration)) (cong isLifecycleAction action))
orchestrationNotRecovery step orchestration (ParentRaises action _) =
  absurd (trans (sym (orchestrationNotLifecycle step orchestration)) (cong isLifecycleAction action))

private
0 orchestrationPrefixDiscipline :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {before, afterState, end : SystemState name key value world error} ->
  (step : Transition before afterState) -> (tail : Transitions afterState end) ->
  PaperOrchestrationStep step -> RegistrationStepProvenance protocol nameEq (transitionAction step) before ->
  ((owner : name) -> NoParentRecovery owner tail) ->
  RegistrationStepDiscipline protocol nameEq (transitionAction step) before tail
orchestrationPrefixDiscipline protocol nameEq {before} step tail
  (PaperInsertStep {actor} {parent} {component} action) provenance noRecovery =
    replace {p = \a => RegistrationStepDiscipline protocol nameEq a before tail} (sym action)
      (o19InsertionDisciplineFromProvenance protocol nameEq actor parent component before tail
        (replace {p = \a => RegistrationStepProvenance protocol nameEq a before} action provenance) noRecovery)
orchestrationPrefixDiscipline protocol nameEq step tail (PaperRetireStep action) _ _ = rewrite action in ()
orchestrationPrefixDiscipline protocol nameEq step tail (PaperRemoveStep action) _ _ = rewrite action in ()

private
0 orchestrationPrefixSafety :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last : SystemState name key value world error} ->
  (earlier : Transitions initial first) -> (left : Transition first middle) -> (right : Transition middle last) ->
  (leftOrch : PaperOrchestrationStep left) -> (rightOrch : PaperOrchestrationStep right) ->
  OccurrenceLicensing (AdjacentOrchestrationOrchestration left right leftOrch rightOrch) ->
  Not (actionOwner (transitionAction left) = actionOwner (transitionAction right)) ->
  RegistrationStepProvenance protocol nameEq (transitionAction left) first ->
  RegistrationStepProvenance protocol nameEq (transitionAction right) middle ->
  (early : CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right)) ->
  (safe : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
    AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safe) NoTransitions))
orchestrationPrefixSafety {first} nameEq keyEq protocol earlier left right leftOrch rightOrch licenses distinct leftProv rightProv early =
  fromPrefix (scanGenerations nameEq 0 [] earlier)
  where
    0 fromPrefix : (prefixScan : GenerationScanResult name key world error value nameEq 0 [] earlier) ->
      (safe : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
        AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safe) NoTransitions))
    fromPrefix prefixScan = fromPair (scanGenerations nameEq (scanFinalOrdinal prefixScan) (scanFinalLive prefixScan)
      (MoreTransitions left (MoreTransitions right NoTransitions)))
      where
        0 fromPair : (pair : GenerationScanResult name key world error value nameEq
          (scanFinalOrdinal prefixScan) (scanFinalLive prefixScan) (MoreTransitions left (MoreTransitions right NoTransitions))) ->
          (safe : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
            AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safe) NoTransitions))
        fromPair pair =
          (MkOrchestrationSwapSafety (earlyApplicationFinal early)
            (Fired {before = first} {afterState = earlyApplicationFinal early} nameEq keyEq
              (transitionAction right) (transitionTag right) (earlyApplicationChecked early)) Refl Refl
            (RegistrationDisciplineStep left (MoreTransitions right NoTransitions)
              (orchestrationPrefixDiscipline protocol nameEq left (MoreTransitions right NoTransitions) leftOrch leftProv
                (\owner => NoParentRecoveryStep right NoTransitions (orchestrationNotRecovery right rightOrch) NoParentRecoveryEnd))
              (RegistrationDisciplineStep right NoTransitions
                (orchestrationPrefixDiscipline protocol nameEq right NoTransitions rightOrch rightProv (\_ => NoParentRecoveryEnd))
                RegistrationDisciplineEnd))
            (scanFinalOrdinal prefixScan) (scanFinalLive prefixScan) (scanFinalOrdinal pair) (scanFinalLive pair) (generationScan pair)
            (\_, _, _, _, _, _, leftInsert, rightInsert, same => distinct
              (trans (cong actionOwner leftInsert) (trans same (sym (cong actionOwner rightInsert))))) licenses **
            AlignedStep (transitionAction right) (transitionTag right) (earlyApplicationChecked early) NoTransitions AlignedEnd)

private
0 occurrenceDiamondFromFacts :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last : SystemState name key value world error} ->
  (earlier : Transitions initial first) -> (left : Transition first middle) -> (right : Transition middle last) ->
  (orientation : AdjacentSwapOrientationEvidence left right) -> OccurrenceLicensing orientation ->
  Not (actionOwner (transitionAction left) = actionOwner (transitionAction right)) ->
  (early : CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right)) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  TraceIndependent name key world error value keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  RegistrationStepProvenance protocol nameEq (transitionAction left) first ->
  RegistrationStepProvenance protocol nameEq (transitionAction right) middle ->
  LocalRelationalDiamond name key world error value nameEq keyEq left right
occurrenceDiamondFromFacts {first} nameEq keyEq protocol earlier left right orientation licenses distinct early
    aligned wellFormed independent leftProv rightProv = build orientation licenses
  where
    earlyStep : Transition first (earlyApplicationFinal early)
    earlyStep = Fired nameEq keyEq (transitionAction right) (transitionTag right) (earlyApplicationChecked early)

    0 earlyAligned : AlignedTransitions name key world error value nameEq keyEq (MoreTransitions earlyStep NoTransitions)
    earlyAligned = AlignedStep (transitionAction right) (transitionTag right) (earlyApplicationChecked early) NoTransitions AlignedEnd

    0 actorDistinct : Not (transitionActor left = transitionActor right)
    actorDistinct same = distinct (trans (sym (o19TransitionActorOwner left)) (trans same (o19TransitionActorOwner right)))

    0 build : (kind : AdjacentSwapOrientationEvidence left right) -> OccurrenceLicensing kind ->
      LocalRelationalDiamond name key world error value nameEq keyEq left right
    build (AdjacentActivationActivation _ _ leftAct rightAct) _ =
      activationActivationDiamondSpike nameEq keyEq left right earlyStep aligned earlyAligned
        Refl Refl leftAct rightAct actorDistinct wellFormed independent
    build (AdjacentActivationOrchestration _ _ leftAct rightOrch) safe =
      activationOrchestrationDiamondSpike nameEq keyEq left right aligned leftAct rightOrch actorDistinct
        (\child, parent, component, inserted, same => safe child parent component inserted
          (trans (sym (o19TransitionActorOwner left)) same)) wellFormed independent
    build (AdjacentOrchestrationActivation _ _ leftOrch rightAct) safe =
      orchestrationActivationDiamondSpike nameEq keyEq left right earlyStep aligned earlyAligned Refl Refl
        leftOrch rightAct actorDistinct
        (\child, parent, component, inserted, same => distinct
          (trans (cong actionOwner inserted) (sym (trans (sym (o19TransitionActorOwner right)) same))))
        (\child, parent, component, inserted, same => safe child parent component inserted
          (trans (sym (o19TransitionActorOwner right)) same)) wellFormed independent
    build (AdjacentOrchestrationOrchestration _ _ leftOrch rightOrch) safe =
      case orchestrationPrefixSafety nameEq keyEq protocol earlier left right leftOrch rightOrch safe distinct leftProv rightProv early of
        (control ** controlAligned) => orchestrationOrchestrationDiamondSpike nameEq keyEq protocol left right
          aligned leftOrch rightOrch actorDistinct control controlAligned

||| Build all four native Lemma-71 diamonds at actual adjacent occurrences.
||| Alignment, well-formedness, provenance and exact Def. 60 independence
||| are inherited from the whole reached trace, never supplied per crossing.
export
0 nativeOccurrenceDiamond :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (later : Transitions last finalState) ->
  (decomposition : appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (orientation : AdjacentSwapOrientationEvidence left right) -> OccurrenceLicensing orientation ->
  Not (actionOwner (transitionAction left) = actionOwner (transitionAction right)) ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right) ->
  LocalRelationalDiamond name key world error value nameEq keyEq left right
nativeOccurrenceDiamond nameEq keyEq protocol source earlier left right later decomposition bundle orientation licenses distinct early =
  case o19SourcePairFacts nameEq keyEq protocol source earlier left right later decomposition bundle of
    (aligned, wellFormed, independent) =>
      occurrenceDiamondFromFacts nameEq keyEq protocol earlier left right orientation licenses distinct early aligned wellFormed independent
        (o19ProvenanceAtOccurrence protocol nameEq source left
          (replace {p = OccursIn left} decomposition (o19PairOccurrence earlier left right later left OccursHere))
          (replayProvenance bundle))
        (o19ProvenanceAtOccurrence protocol nameEq source right
          (replace {p = OccursIn right} decomposition (o19PairOccurrence earlier left right later right (OccursLater OccursHere)))
          (replayProvenance bundle))
