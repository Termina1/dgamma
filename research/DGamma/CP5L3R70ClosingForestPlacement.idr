module DGamma.CP5L3R70ClosingForestPlacement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceSortPlacement
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5L3R14DeletionFoldOrdinalBound
import DGamma.CP5L3R15EmptyCoverageOccurrence
import DGamma.CP5L3R15SurvivorAtZero
import DGamma.CP5L3R15TerminalAvailability
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R70ClosingForestProtocol
import DGamma.CP5L3R70ClosingForestReduction
import DGamma.CP5L3R70ClosingForestUnique
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5RootOrchestrationTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Control.Relation
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 forestRootSiteLaw : Nat -> ForestAction -> Type
forestRootSiteLaw site (OInsert _ Root _) = LTE site 1
forestRootSiteLaw _ _ = Unit

0 forestRootSites : (side : Bool) -> L3R10WordSiteLaws forestRootSiteLaw 0 (forestWord side)
forestRootSites side =
  L3R10WordLawsNext LTEZero $ L3R10WordLawsNext (LTESucc LTEZero) $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext () L3R10WordLawsEnd

0 forestOriginalRootBound : (side : Bool) -> {root : Nat} -> {component : ForestComponent} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (forestTrace side)) ->
  LTE (locatedActionOrdinal birth) 1
forestOriginalRootBound side {root} {component} birth = l3r10ConsumeSiteLaw {start = 0}
  (l3r10CheckedWordSite (forestLabels side) (locatedActionOrdinal birth) (OInsert root Root component)
    (rawClosingActionAtLocated Nat Void Unit Void (const Unit) (forestTrace side) (OInsert root Root component) birth))
  (forestRootSites side)

0 forestReducedRootBound : (side : Bool) -> (reduction : ForestReduction side) ->
  {root : Nat} -> {component : ForestComponent} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (reducedTrace reduction)) ->
  LTE (locatedActionOrdinal birth) 1
forestReducedRootBound side reduction birth =
  transitive (l3r14DeletionFoldOrdinalBound (reductionDeletionDerivation reduction) birth)
    (forestOriginalRootBound side (replayActionOrigin (reductionOccurrenceCorrespondence reduction) birth))

0 forestFirstAction : ForestAction
forestFirstAction = OInsert 0 Root forestShort

0 forestAtHead : {word : List ForestAction} -> {end : ForestState} ->
  {tape : Transitions forestEmpty end} -> L3R7CheckedWord forestNames forestKeys (forestFirstAction :: word) tape ->
  (found : LocatedActionOccurrence forestFirstAction tape **
    (locatedActionOrdinal found = 0, RootOrchestrationStep forestNames (locatedTransition found)))
forestAtHead (L3R7CheckedNext {middle} _ tag checked _ tail _) =
  (MkLocatedActionOccurrence forestEmpty middle NoTransitions (Fired forestNames forestKeys forestFirstAction tag checked)
    tail Refl Refl ** (Refl, RootInsertStep Refl))

0 forestOriginalFirst : (side : Bool) ->
  (found : LocatedActionOccurrence forestFirstAction (forestTrace side) **
    (locatedActionOrdinal found = 0, RootOrchestrationStep forestNames (locatedTransition found)))
forestOriginalFirst side = forestAtHead (forestLabels side)

0 forestOriginalFirstZero : (side : Bool) -> (birth : LocatedActionOccurrence forestFirstAction (forestTrace side)) ->
  locatedActionOrdinal birth = 0
forestOriginalFirstZero side birth = case forestOriginalFirst side of
  (found ** (zero, _)) => trans
    (uniqueInsertionPosition (forestUnique side) 0 Root Root forestShort forestShort birth found) zero

0 forestReducedHead : (side : Bool) -> (reduction : ForestReduction side) ->
  rawClosingActionAt Nat Void Unit Void (const Unit) 0 (reducedTrace reduction) = Just forestFirstAction
forestReducedHead side reduction = case forestOriginalFirst side of
  (found ** (_, root)) => fromRight (rootActionForward Nat Void Unit Void (const Unit) forestNames
    (forestTrace side) (reducedTrace reduction) (reductionSameExternalInputs reduction) forestFirstAction
    (rootActionFromLocated Nat Void Unit Void (const Unit) forestNames (forestTrace side) forestFirstAction found root))
  where
    0 fromRight : RootActionOccurs Nat Void Unit Void (const Unit) forestNames forestFirstAction (reducedTrace reduction) ->
      rawClosingActionAt Nat Void Unit Void (const Unit) 0 (reducedTrace reduction) = Just forestFirstAction
    fromRight seen = atZero (rootActionLocated Nat Void Unit Void (const Unit) forestNames
      (reducedTrace reduction) forestFirstAction seen)
      where
        0 atZero : (birth : LocatedActionOccurrence forestFirstAction (reducedTrace reduction)) ->
          rawClosingActionAt Nat Void Unit Void (const Unit) 0 (reducedTrace reduction) = Just forestFirstAction
        atZero birth = replace {p = \site => rawClosingActionAt Nat Void Unit Void (const Unit)
          site (reducedTrace reduction) = Just forestFirstAction}
          (l3r15SurvivorAtZero (reductionDeletionDerivation reduction) (forestOriginalFirstZero side) birth)
          (rawClosingActionAtLocated Nat Void Unit Void (const Unit) (reducedTrace reduction) forestFirstAction birth)

0 forestRightFalse : (p : Bool) -> (p && False) = False
forestRightFalse False = Refl
forestRightFalse True = Refl

0 forestRootBlocksHead : {before, middle, cut : ForestState} ->
  {rest : Transitions middle cut} -> (component : ForestComponent) ->
  (step : Transition before middle) ->
  (later : AvailabilityTrace Nat Void Unit Void (const Unit) rest) ->
  transitionAction step = forestFirstAction ->
  rootCutCompatible Nat Void Unit Void (const Unit) forestNames forestKeys component 0
    (AvailabilityStep before step rest later) = False
forestRootBlocksHead {before} component (Fired ne ke action tag checked) later exact = case exact of
  Refl => forestRightFalse (rootDeclaredProvisionsFree Nat Void Unit Void (const Unit) forestKeys component before)

0 forestEarlierZero : {count : Nat} -> (earlier : Nat) -> LTE count 1 -> LT earlier count -> earlier = 0
forestEarlierZero Z _ _ = Refl
forestEarlierZero (S earlier) bound less = void (notBelowOne (transitive less bound))
  where
    0 notBelowOne : LTE (S (S earlier)) 1 -> Void
    notBelowOne (LTESucc inner) = succNotLTEzero inner

0 forestCutsBlocked :
  {cut, end : ForestState} -> {prior : Transitions forestEmpty cut} ->
  (component : ForestComponent) ->
  (trail : AvailabilityTrace Nat Void Unit Void (const Unit) prior) ->
  (post : Transitions cut end) ->
  rawClosingActionAt Nat Void Unit Void (const Unit) 0 (appendTransitions prior post) = Just forestFirstAction ->
  LTE (transitionCount prior) 1 -> (earlier : Nat) -> LT earlier (transitionCount prior) ->
  rootCutCompatible Nat Void Unit Void (const Unit) forestNames forestKeys component earlier trail = False
forestCutsBlocked component (AvailabilityEnd _) post head bound earlier less = void (succNotLTEzero less)
forestCutsBlocked component (AvailabilityStep {middle} _ step rest later) post head bound earlier less =
  replace {p = \site => rootCutCompatible Nat Void Unit Void (const Unit) forestNames forestKeys
    component site (AvailabilityStep forestEmpty step rest later) = False}
    (sym (forestEarlierZero earlier bound less)) (forestRootBlocksHead component step later (headAction step head))
  where
    0 headAction : (edge : Transition forestEmpty middle) ->
      rawClosingActionAt Nat Void Unit Void (const Unit) 0 (MoreTransitions edge (appendTransitions rest post)) =
        Just forestFirstAction -> transitionAction edge = forestFirstAction
    headAction (Fired ne ke action tag checked) found = justInjective found

0 forestInsertSource : (side : Bool) -> (reduction : ForestReduction side) ->
  {root : Nat} -> {component : ForestComponent} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (reducedTrace reduction)) ->
  ( lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{forestNames} root (registry (actionBeforeState birth)) = Nothing
  , rootDeclaredProvisionsFree Nat Void Unit Void (const Unit) forestKeys component (actionBeforeState birth) = True )
forestInsertSource side reduction {root} {component} birth = sortInsertSource forestNames forestKeys root Root component
  (actionBeforeState birth) (actionAfterState birth) (transitionTag (locatedTransition birth))
  (retirementAlignedLocatedRaw Nat Void Unit Void (const Unit) forestNames forestKeys (reducedTrace reduction)
    (replayAligned (chainReplayCapital (reducedPremises reduction))) (OInsert root Root component) birth)

0 forestEarliestRoot : (side : Bool) -> (reduction : ForestReduction side) ->
  {root : Nat} -> {component : ForestComponent} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (reducedTrace reduction)) ->
  EarliestAvailableRootBirth Nat Void Unit Void (const Unit) forestNames forestKeys
    (reducedTrace reduction) root component birth
forestEarliestRoot side reduction {component} birth =
  case l3r15TerminalAvailability forestNames forestKeys component (beforeActionOccurrence birth)
    (snd (forestInsertSource side reduction birth)) of
    (trail ** available) => MkEarliestAvailableRootBirth trail available
      (forestCutsBlocked component trail (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))
        (replace {p = \tape => rawClosingActionAt Nat Void Unit Void (const Unit) 0 tape = Just forestFirstAction}
          (sym (actionOccurrenceDecomposition birth)) (forestReducedHead side reduction))
        (forestReducedRootBound side reduction birth))

||| The canonical placement is checked at every actual root birth. A prior
||| cut would have to cross the first external input, never a permitted move.
export
0 forestPlacement : (side : Bool) -> (reduction : ForestReduction side) ->
  CanonicalInputPlacement Nat Void Unit Void (const Unit) forestNames forestKeys (reducedFinal reduction)
    [] (reducedTrace reduction) (reducedTrace reduction)
forestPlacement side reduction = MkCanonicalInputPlacement
  (sameExternalOrchestrationReflexiveSpike forestNames (reducedTrace reduction))
  (forestEarliestRoot side reduction)
  (\birth => fst (forestInsertSource side reduction birth))
  (\_, occurrence, lifecycle, _ => void (l3r15EmptyCoverageOccurrence
    (forestReductionCoverage side reduction) occurrence lifecycle))
  (\_, _, member, _, _, _ => absurd member)
