module DGamma.CP5CanonicalTransientStrategy

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4SupportQuiescence
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalTransientIndependent
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5CanonicalTransientBirthOrder
import DGamma.CP5CanonicalTransientBlock
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 transientFinal : TransientState
transientFinal = certifiedFinal (transientTape False)

public export
0 transientSource : Transitions transientStart transientFinal
transientSource = certifiedTrace (transientTape False)

private
0 parentSupported : isSupported @{transientNames} @{transientKeys} 0 transientFinal = True
parentSupported = rewrite cong fst (transientEndpoints False) in Refl

||| Excludes ALL native sorted results, with any support ordering and any
||| forced-root bundle, not just the separately executable packed word.
export
0 noTransientSortedTrace : (protocol : RegistrationProtocol Bool (const Unit) Unit Unit) ->
  (ordering : SupportOrderingCapital Nat Bool Unit Unit (const Unit) transientNames transientKeys transientFinal) ->
  Not (SortedClosingFreeTrace Nat Bool Unit Unit (const Unit) protocol transientNames transientKeys transientSource ordering)
noTransientSortedTrace protocol ordering sorted =
  blockRejectsTransientKey transientNames transientKeys 0 False protocol
    (sortedTrace sorted) (replayAligned (sortedPremises sorted)) (replayProvenance (sortedPremises sorted)) Refl
    (sortedBlock sorted 0 (orderComplete (orderedSupportLinearization ordering) 0 parentSupported))
    (trans (sym (keyedLabelInvariant False (birthRole transientNames 0) (sortingAdjacentDerivation sorted))) sourceBirthRoles)

private
0 assembleReplayCapital : {lastState : TransientState} ->
  (trace : Transitions transientStart lastState) ->
  AlignedTransitions Nat Bool Unit Unit (const Unit) transientNames transientKeys trace ->
  RegistrationDiscipline transientProtocol transientNames trace ->
  quiet @{transientNames} @{transientKeys} lastState = True -> noFailedFibers lastState = True ->
  TraceComponentsTotal transientNames transientKeys trace ->
  TraceIndependent Nat Bool Unit Unit (const Unit) transientKeys trace ->
  ReplayInvariantBundle Nat Bool Unit Unit (const Unit) transientProtocol transientNames transientKeys trace
assembleReplayCapital {lastState} trace aligned discipline quietEnd healthy totality independent =
  MkReplayInvariantBundle aligned discipline Refl Refl
    (alignedTraceWellFormedEnd transientNames transientKeys trace aligned Refl)
    quietEnd healthy totality independent provenance ranked parentRanks
    (disciplinedEndpointPrecedenceAcyclic transientProtocol transientNames transientKeys lastState reached discipline)
    (supportCombinedWellFounded transientProtocol transientNames lastState ranked parentRanks)
    (deletionPremisesGiveSupportMatchesActive transientProtocol transientNames transientKeys transientStart lastState
      trace aligned discipline Refl Refl quietEnd healthy totality)
  where
    0 reached : ReachedFromEmpty Nat Bool Unit Unit (const Unit) transientNames transientKeys lastState
    reached = MkReachedFromEmpty transientStart trace aligned Refl Refl

    0 provenance : RegistrationProvenance transientProtocol transientNames trace
    provenance = registrationDisciplineProvenance transientProtocol transientNames trace discipline

    0 ranked : RegistryProtocolRanked transientProtocol transientNames lastState
    ranked = reachedRegistryProtocolRanked transientProtocol transientNames transientKeys reached provenance

    0 parentRanks : RegistryParentRanksIncrease transientProtocol transientNames lastState
    parentRanks = reachedRegistryParentRanksIncrease transientProtocol transientNames transientKeys reached provenance

export
0 transientReplayCapital : ReplayInvariantBundle Nat Bool Unit Unit (const Unit) transientProtocol transientNames transientKeys transientSource
transientReplayCapital = assembleReplayCapital {lastState = transientFinal} transientSource
  (transientAlignment False) transientDiscipline (cong (fst . snd) (transientEndpoints False))
  (cong (snd . snd) (transientEndpoints False)) (certifiedTotality (transientTape False)) (transientIndependent False)

private
0 occurUnder : {first, cut, end, before, after : TransientState} ->
  (prior : Transitions first cut) -> {tail : Transitions cut end} ->
  {step : Transition before after} -> OccursIn step tail -> OccursIn step (appendTransitions prior tail)
occurUnder NoTransitions occurrence = occurrence
occurUnder (MoreTransitions _ rest) occurrence = OccursLater (occurUnder rest occurrence)

private
0 closedUnloadOccurrence : {first, end : TransientState} -> {actor : Nat} ->
  {global : Transitions first end} ->
  (located : LocatedClosedEpisode Nat Bool Unit Unit (const Unit) transientNames transientKeys actor global) ->
  OccursIn (unloadTransition (closing (locatedEpisode located))) global
closedUnloadOccurrence located = replace {p = OccursIn (unloadTransition (closing (locatedEpisode located)))}
  (locatedDecomposition located)
  (occurUnder (traceBeforeOpening located) (OccursLater insideThenAfter))
  where
    0 insideThenAfter : OccursIn (unloadTransition (closing (locatedEpisode located)))
      (appendTransitions (closedTransitions (locatedEpisode located)) (traceAfterClosing located))
    insideThenAfter = replace {p = OccursIn (unloadTransition (closing (locatedEpisode located)))}
      (sym (appendTransitionsAssociative (closedInside (locatedEpisode located))
        (MoreTransitions (unloadTransition (closing (locatedEpisode located))) NoTransitions) (traceAfterClosing located)))
      (occurUnder (closedInside (locatedEpisode located))
        {tail = MoreTransitions (unloadTransition (closing (locatedEpisode located))) (traceAfterClosing located)} OccursHere)

export
0 transientClosingFree : NoClosingEpisodes Nat Bool Unit Unit (const Unit) transientNames transientKeys transientSource
transientClosingFree actor located = unloadAbsentAtOccurrence (unloadTransition (closing (locatedEpisode located))) Refl
  (transientNoUnload False actor) (closedUnloadOccurrence located)

export
0 transientShape : ClosingFreeTraceShape Nat Bool Unit Unit (const Unit) transientNames transientKeys transientSource
transientShape = closingFreeTraceShapeSpike transientNames transientKeys transientProtocol {initial = transientStart}
  {finalState = transientFinal} transientSource transientClosingFree transientReplayCapital

export
0 transientOrdering : SupportOrderingCapital Nat Bool Unit Unit (const Unit) transientNames transientKeys transientFinal
transientOrdering = MkSupportOrderingCapital [0] (MkLinearizesSupport (UniqueCons uninhabited UniqueNil)
  sound complete paths)
  where
    0 sound : (actor : Nat) -> Elem actor [0] -> isSupported @{transientNames} @{transientKeys} actor transientFinal = True
    sound _ Here = parentSupported
    sound _ (There no) = void (uninhabited no)

    0 complete : (actor : Nat) -> isSupported @{transientNames} @{transientKeys} actor transientFinal = True -> Elem actor [0]
    complete Z _ = Here
    complete (S actor) supported = void (absurd
      (trans (sym (cong (listMember @{transientNames} (S actor)) (cong fst (transientEndpoints False)))) supported))

    0 paths : (lower, upper : Nat) -> SupportPath transientNames transientFinal lower upper ->
      Elem lower [0] -> Elem upper [0] -> BeforeIn lower upper [0]
    paths _ _ path Here Here = void (replaySupportWellFounded transientReplayCapital 0 path)
    paths _ _ path (There never) _ = void (uninhabited never)
    paths _ _ path _ (There never) = void (uninhabited never)

||| Non-vacuous failure of strategy production from the sorting antecedents.
||| Every argument to the existing sorter is supplied here for the same
||| reached tape, including the complete native equation-55 independence
||| witness and exact raw-name uniqueness. Only the proposed strategy is
||| abstract, and it would produce a universally excluded sorted result.
export
0 noTransientSortStrategy :
  (ordering : SupportOrderingCapital Nat Bool Unit Unit (const Unit) transientNames transientKeys transientFinal) ->
  Not (ClosingFreeSortStrategy Nat Bool Unit Unit (const Unit) transientProtocol transientNames transientKeys transientSource ordering)
noTransientSortStrategy ordering strategy = noTransientSortedTrace transientProtocol ordering
  (sortClosingFreeTraceSpike transientNames transientKeys transientProtocol {initial = transientStart} {finalState = transientFinal}
    transientSource transientReplayCapital transientShape ordering (transientUniqueNames False) strategy)

export
0 transientSingletonHasNoSortStrategy :
  Not (ClosingFreeSortStrategy Nat Bool Unit Unit (const Unit) transientProtocol transientNames transientKeys transientSource transientOrdering)
transientSingletonHasNoSortStrategy = noTransientSortStrategy transientOrdering

public export
0 packedFinal : TransientState
packedFinal = certifiedFinal (transientTape True)

public export
0 packedSource : Transitions transientStart packedFinal
packedSource = certifiedTrace (transientTape True)

export
0 packedReplayCapital : ReplayInvariantBundle Nat Bool Unit Unit (const Unit) transientProtocol transientNames transientKeys packedSource
packedReplayCapital = assembleReplayCapital {lastState = packedFinal} packedSource
  (transientAlignment True) packedDiscipline (cong (fst . snd) (transientEndpoints True))
  (cong (snd . snd) (transientEndpoints True)) (certifiedTotality (transientTape True)) (transientIndependent True)

private
0 packedClosingFree : NoClosingEpisodes Nat Bool Unit Unit (const Unit) transientNames transientKeys packedSource
packedClosingFree actor located = unloadAbsentAtOccurrence (unloadTransition (closing (locatedEpisode located))) Refl
  (transientNoUnload True actor) (closedUnloadOccurrence located)

export
0 packedShape : ClosingFreeTraceShape Nat Bool Unit Unit (const Unit) transientNames transientKeys packedSource
packedShape = closingFreeTraceShapeSpike transientNames transientKeys transientProtocol {initial = transientStart}
  {finalState = packedFinal} packedSource packedClosingFree packedReplayCapital
