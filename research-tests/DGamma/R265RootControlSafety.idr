module DGamma.R265RootControlSafety

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Build the native O/O safety on the checked early control and the
||| scan of the real prefix. Insertion-specific duties are ruled out by
||| the right control's literal request, for both Retire and Remove.
public export
0 r265RootControlSafety : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, first, middle, last : SystemState name key value world error} ->
  (front : Transitions initial first) -> (left : Transition first middle) -> (right : Transition middle last) ->
  RegistrationDiscipline protocol nameEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  {child : name} -> {action : Action name key value world error} -> (control : O19LocalControl child action) ->
  transitionAction right = action ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right) ->
  (safety : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
    AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safety) NoTransitions))
r265RootControlSafety {name} {key} {world} {error} {value} protocol nameEq keyEq {first} front left right discipline control request early =
  atPrefix (scanGenerations nameEq Z [] front)
  where
    0 atPrefix : (prefixScan : GenerationScanResult name key world error value nameEq Z [] front) ->
      (safety : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
        AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safety) NoTransitions))
    atPrefix prefixScan = atPair (scanGenerations nameEq (scanFinalOrdinal prefixScan) (scanFinalLive prefixScan)
      (MoreTransitions left (MoreTransitions right NoTransitions)))
      where
        0 atPair : GenerationScanResult name key world error value nameEq (scanFinalOrdinal prefixScan) (scanFinalLive prefixScan)
          (MoreTransitions left (MoreTransitions right NoTransitions)) ->
          (safety : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
            AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safety) NoTransitions))
        atPair pairScan =
          (MkOrchestrationSwapSafety (earlyApplicationFinal early)
            (Fired {before = first} {afterState = earlyApplicationFinal early} nameEq keyEq
              (transitionAction right) (transitionTag right) (earlyApplicationChecked early)) Refl Refl discipline
            (scanFinalOrdinal prefixScan) (scanFinalLive prefixScan) (scanFinalOrdinal pairScan)
            (scanFinalLive pairScan) (generationScan pairScan)
            (\_, other, _, parent, _, payload, _, inserted =>
              void (o19ControlRejectsInsertion control other parent payload (trans (sym request) inserted)))
            (\_, _, other, parent, _, payload, _, inserted =>
              void (o19ControlRejectsInsertion control other (ChildOf parent) payload (trans (sym request) inserted))) **
           AlignedStep (transitionAction right) (transitionTag right) (earlyApplicationChecked early) NoTransitions AlignedEnd)
