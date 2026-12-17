module DGamma.R243ActualCrossing

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R243ConsecutivePlan
import Decidable.Equality

%default total
%unbound_implicits off

||| A two-Step witness for these exact R240 results. The crossing plan
||| gives the original root/Begin and root/Finish coordinates, using the
||| actual intermediate source and exact original/target tapes.
public export
0 r243ActualCrossing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
    (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))) **
    (O19GlobalCrossingPlan name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
       (identityActionRegistrationReplayCorrespondence (r240OriginalWithTail input tail)) chain
       [(transitionCount (r239Front input), S (transitionCount (r239Front input))),
        (transitionCount (r239Front input), S (S (transitionCount (r239Front input))))],
     finiteAdjacentSwapNodeCount chain = 2,
     {action : Action name key value world error} ->
     (location : LocatedActionOccurrence action (swappedTrace (finishResult (DPair.snd
       (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))) ->
     replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) location =
       replayActionOrigin (swappedOccurrenceCorrespondence (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises))
         (replayActionOrigin (swappedOccurrenceCorrespondence (finishResult (DPair.snd
           (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)))) location)))
r243ActualCrossing {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty =
  observe (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)
    (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)
    (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)
  where
    0 observe :
      (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (r240SourceRoot input) (beginTransition (sourceOpening input))) ->
      (firstNode : AdjacentSwapResult name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
        (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail) diamond) ->
      (second : (view : R240SuffixHead (replayedSuffix firstNode) (LAdvance actor) **
        R240FinishSwap name key world error value protocol nameEq keyEq (swappedTrace firstNode)
          (appendTransitions (r239Front input) (MoreTransitions (movedRight diamond) NoTransitions))
          (movedLeft diamond) (suffixHead view) (suffixRest view))) ->
      (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
        (swappedTrace (finishResult (DPair.snd second))) **
        (O19GlobalCrossingPlan name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
           (identityActionRegistrationReplayCorrespondence (r240OriginalWithTail input tail)) chain
           [(transitionCount (r239Front input), S (transitionCount (r239Front input))),
            (transitionCount (r239Front input), S (S (transitionCount (r239Front input))))],
         finiteAdjacentSwapNodeCount chain = 2,
         {action : Action name key value world error} ->
         (location : LocatedActionOccurrence action (swappedTrace (finishResult (DPair.snd second)))) ->
         replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) location =
           replayActionOrigin (swappedOccurrenceCorrespondence firstNode)
             (replayActionOrigin (swappedOccurrenceCorrespondence (finishResult (DPair.snd second))) location)))
    observe diamond firstNode (view ** secondNode) = r243ConsecutivePlan
      (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input) (beginTransition (sourceOpening input)) (r240SourceSuffix input tail)
      (AdjacentOrchestrationActivation (r240SourceRoot input) (beginTransition (sourceOpening input))
        (PaperInsertStep Refl) (PaperBeginStep Refl Refl)) diamond firstNode (suffixHead view) (suffixRest view)
      (AdjacentOrchestrationActivation (movedLeft diamond) (suffixHead view)
        (PaperInsertStep (movedLeftAction diamond)) (PaperFinishStep (suffixAction view)
          (r240SealedHeadTag (r240OriginalWithTail input tail) (r239Front input) (r240SourceRoot input)
            (beginTransition (sourceOpening input)) (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))
            tail diamond firstNode view))) (finishDiamond secondNode) (finishResult secondNode)
