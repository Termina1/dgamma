module DGamma.CP5L3R7ClosedYieldTarget

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R5LocatedYield
import DGamma.CP5L3R7RegistrationPreservesYield
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Replay the local cursor frame at the classified ORIGINAL birth itself.
||| No callback execution is fabricated: the source provenance's entire
||| Reloading fiber survives its real Insert, including its unconsumed step.
export
0 l3r7ClosedYieldTarget :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq trace stamp) ->
  lookupFiber @{nameEq} (deletedParent closed) (registry (registrationAfter (deletedOccurrence closed))) =
    Just (parentFiberAtYield (l3r5LocatedYield protocol nameEq (deletedOccurrence closed)
      (replayProvenance (chainReplayCapital premises))))
l3r7ClosedYieldTarget {name} {key} {world} {error} {value}
  nameEq keyEq protocol trace premises {stamp}
  (MkDeletedGenerationClassification parent component birth stampExact laterClose) =
    atHead birth (snd (alignedAppendSplit (beforeRegistration birth)
      (MoreTransitions (registrationTransition birth) (afterRegistration birth))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym (registrationDecomposition birth)) (replayAligned (chainReplayCapital premises)))))
  where
    0 atHead :
      (occurrence : LocatedGeneratedRegistration (generationName stamp) parent component trace) ->
      AlignedTransitions name key world error value nameEq keyEq
        (MoreTransitions (registrationTransition occurrence) (afterRegistration occurrence)) ->
      lookupFiber @{nameEq} parent (registry (registrationAfter occurrence)) =
        Just (parentFiberAtYield (l3r5LocatedYield protocol nameEq occurrence
          (replayProvenance (chainReplayCapital premises))))
    atHead occurrence aligned =
      l3r7RegistrationPreservesYield nameEq keyEq protocol (generationName stamp) parent component
        (registrationBefore occurrence) (registrationAfter occurrence) (transitionTag (registrationTransition occurrence))
        (replace {p = \observed => checkedApplyAction @{nameEq} @{keyEq} observed
          (registrationBefore occurrence) = Just (transitionTag (registrationTransition occurrence), registrationAfter occurrence)}
          (registrationAction occurrence) (headChecked aligned))
        (l3r5LocatedYield protocol nameEq occurrence (replayProvenance (chainReplayCapital premises)))
      where
        0 headChecked : {before, afterState, end : SystemState name key value world error} ->
          {edge : Transition before afterState} -> {rest : Transitions afterState end} ->
          AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
          checkedApplyAction @{nameEq} @{keyEq} (transitionAction edge) before = Just (transitionTag edge, afterState)
        headChecked (AlignedStep _ _ exact _ _) = exact
