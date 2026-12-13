module DGamma.R243ActualSiteOrigins

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239PhysicalTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R240ActualOutcome
import DGamma.R243ActualCrossing
import DGamma.R243ReachedSiteOrigins
import Decidable.Equality

%default total
%unbound_implicits off

||| On the exact R240 second trace, retrieve the real original ordinal of
||| each measured reached occurrence using the actual two-node plan's map.
public export
0 r243ActualSiteOrigins :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (DPair.fst
     (r243ActualCrossing protocol nameEq keyEq owner actor root component input tail premises empty)))
     (actualOccurrence (reachedBeginSite (r240ActualReachedSites protocol nameEq keyEq owner actor root component input tail premises empty)))) =
       S (transitionCount (r239Front input)),
   locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (DPair.fst
     (r243ActualCrossing protocol nameEq keyEq owner actor root component input tail premises empty)))
     (actualOccurrence (reachedFinishSite (r240ActualReachedSites protocol nameEq keyEq owner actor root component input tail premises empty)))) =
       S (S (transitionCount (r239Front input))),
   locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (DPair.fst
     (r243ActualCrossing protocol nameEq keyEq owner actor root component input tail premises empty)))
     (actualOccurrence (reachedRootSite (r240ActualReachedSites protocol nameEq keyEq owner actor root component input tail premises empty)))) =
       transitionCount (r239Front input))
r243ActualSiteOrigins {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty =
  observe (r240BeginDiamond protocol nameEq keyEq owner actor root component input tail premises)
    (r240FirstSwap protocol nameEq keyEq owner actor root component input tail premises)
    (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty)
    (DPair.fst (r243ActualCrossing protocol nameEq keyEq owner actor root component input tail premises empty))
    (Builtin.snd (Builtin.snd (DPair.snd (r243ActualCrossing protocol nameEq keyEq owner actor root component input tail premises empty))))
    (r240ActualReachedSites protocol nameEq keyEq owner actor root component input tail premises empty)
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
        (swappedTrace (finishResult (DPair.snd second)))) ->
      (0 follows : {action : Action name key value world error} ->
        (location : LocatedActionOccurrence action (swappedTrace (finishResult (DPair.snd second)))) ->
        replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) location =
          replayActionOrigin (swappedOccurrenceCorrespondence firstNode)
            (replayActionOrigin (swappedOccurrenceCorrespondence (finishResult (DPair.snd second))) location)) ->
      (sites : R240ReachedSites actor root component (transitionCount (r239Front input))
        (swappedTrace (finishResult (DPair.snd second)))) ->
      (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (actualOccurrence (reachedBeginSite sites))) =
        S (transitionCount (r239Front input)),
       locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (actualOccurrence (reachedFinishSite sites))) =
        S (S (transitionCount (r239Front input))),
       locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (actualOccurrence (reachedRootSite sites))) =
        transitionCount (r239Front input))
    observe diamond firstNode (view ** node) chain follows sites =
      r243ReachedSiteOrigins (r239Front input) diamond firstNode (finishResult node) chain follows sites
