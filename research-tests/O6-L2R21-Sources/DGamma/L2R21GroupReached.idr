module DGamma.L2R21GroupReached

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19Root5Passage
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality

import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import DGamma.L2R17ExternalWord
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexFixture
import DGamma.L2R17LexNative
import DGamma.L2R17PhaseInterval
import DGamma.L2R18AnchorPassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R19Hoisted
import DGamma.L2R19PrefixPhases
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Vect
import Decidable.Decidable
import Decidable.Equality.Core
import Prelude.EqOrd
import Prelude.Num

import DGamma.L2R19PhaseStructure
import DGamma.L2R20Frontier

import DGamma.L2R20ReleaseBarrier

import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireNormalize

import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R18HistoryCut
import DGamma.L2R20RetireFixture
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R21Terminal

import DGamma.L2R21Group
import DGamma.L2R21GroupTerminal

import DGamma.L2R21GroupFixture
import DGamma.L2R7PlacedCoverage
import DGamma.L2R5CurrentCut

%default total
%unbound_implicits off

||| The exact terminal trace index returned by the normalizer, not an
||| evaluator's replacement or a same-word independent trace.
public export
0 groupReachedTrace : Transitions (groupState 0) (groupEnd twoRootsNormalized)
groupReachedTrace = appendTransitions (episodePrefixTrace groupReleaseEpisode)
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert 4 Root (anchorComponent True)) OInsertTag (gRoot4 groupFixtureChecks))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 5 Root (anchorComponent False)) OInsertTag (groupSecondCheck twoRootsNormalized)) (groupSuffix twoRootsNormalized)))

||| Second birth is located in its own right on the actual reached trace.
||| Its pre-index includes the literal first root, never an exchanged word.
public export
0 groupReachedSecond : LocatedActionOccurrence (OInsert 5 Root (anchorComponent False)) groupReachedTrace
groupReachedSecond = MkLocatedActionOccurrence (groupState 6) (groupAfterSecond twoRootsNormalized)
  (appendTransitions (episodePrefixTrace groupReleaseEpisode) (MoreTransitions firstEdge NoTransitions))
  secondEdge (groupSuffix twoRootsNormalized) Refl
  (appendTransitionsAssociative (episodePrefixTrace groupReleaseEpisode) (MoreTransitions firstEdge NoTransitions)
    (MoreTransitions secondEdge (groupSuffix twoRootsNormalized)))
  where
    0 firstEdge : Transition (groupState 5) (groupState 6)
    firstEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
      OInsertTag (gRoot4 groupFixtureChecks)
    0 secondEdge : Transition (groupState 6) (groupAfterSecond twoRootsNormalized)
    secondEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False))
      OInsertTag (groupSecondCheck twoRootsNormalized)

||| The complete-group producer covers the physically second member in
||| both grammars, with the old lane proof embedded by constructors.
public export
0 groupReachedSecondInProduction : DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) groupReachedTrace (OInsert 5 Root (anchorComponent False)) 6
groupReachedSecondInProduction = productionBundleMember
  (groupTerminalCoverage {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {actor = 0} {seed = 4} {later = 5}
    {firstComp = anchorComponent True} {nextComp = anchorComponent False} {n = 2}
    {initial = groupState 0} {boundary = groupState 5} {afterFirst = groupState 6} {oldEnd = groupState 9}
    groupReleaseEpisode {base = groupBase} {firstCheck = gRoot4 groupFixtureChecks} groupReady groupNoSecondRelease
    twoRootsNormalized Refl 5 (anchorComponent False) groupReachedSecond)

||| Both nonempty sets are actually free at their respective native birth
||| sources. The second site's check sees existing Root4 with its True key.
public export
0 groupReachedAvailable :
  (DGamma.CP5AvailabilityAwarePlacement.rootDeclaredProvisionsFree Nat Bool Unit String (\key => Unit)
      (snd fixtureDictionaries) (anchorComponent True) (groupState 5) = True,
   DGamma.CP5AvailabilityAwarePlacement.rootDeclaredProvisionsFree Nat Bool Unit String (\key => Unit)
      (snd fixtureDictionaries) (anchorComponent False) (groupState 6) = True)
groupReachedAvailable =
  (checkedRootCurrentAvailable (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (anchorComponent True)
    (groupState 5) (groupState 6) OInsertTag (gRoot4 groupFixtureChecks),
   checkedRootCurrentAvailable (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (anchorComponent False)
    (groupState 6) (groupAfterSecond twoRootsNormalized) OInsertTag (groupSecondCheck twoRootsNormalized))

public export
0 groupSourceTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit)
  (appendTransitions (episodePrefixTrace groupReleaseEpisode)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
      OInsertTag (gRoot4 groupFixtureChecks))
      (appendTransitions (fst groupSourceRun) (MoreTransitions
        (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False))
          OInsertTag (gRoot5 groupFixtureChecks)) NoTransitions))))
groupSourceTrail = groupSchedule {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {seed = 4} {later = 5} {owner = 0}
  {firstComp = anchorComponent True} {nextComp = anchorComponent False}
  groupBase (gRoot4 groupFixtureChecks) (snd groupSourceRun) (gRoot5 groupFixtureChecks) (RetireEmpty (groupState 9))

||| Actual source distance vector and two same-anchor targets. Root5's
||| target is rank one (6), not rank zero (the shared release cut 5).
public export
0 groupSourceMeasure :
  (map catalogOrdinal (scanRootCatalog 0 groupSourceTrail) = [5, 8],
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) groupSourceTrail 5 = 5,
   targetPosition (fst fixtureDictionaries) (snd fixtureDictionaries) groupSourceTrail 8 = 6,
   toList (externalRootMeasure (fst fixtureDictionaries) (snd fixtureDictionaries) groupSourceTrail) = [0, 2])
groupSourceMeasure = (Refl, Refl, Refl, Refl)

public export
0 groupReachedTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) groupReachedTrace
groupReachedTrail = groupSchedule {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {seed = 4} {later = 5} {owner = 0}
  {firstComp = anchorComponent True} {nextComp = anchorComponent False}
  groupBase (gRoot4 groupFixtureChecks) (RetireEmpty (groupState 6)) (groupSecondCheck twoRootsNormalized) (groupSuffixRun twoRootsNormalized)

||| Exercise the terminal family on the actual order-forced second birth.
||| It is not accepted vacuously by absence of a closure witness.
public export
0 groupReachedSecondPhase : ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
  groupReachedTrail (MkRootCatalogEntry 6 5 (anchorComponent False))
groupReachedSecondPhase = groupSchedulePhases {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
  {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {seed = 4} {later = 5} {owner = 0}
  {firstComp = anchorComponent True} {nextComp = anchorComponent False} {n = 0} {m = groupSuffixCount twoRootsNormalized}
  {initial = groupState 0} {boundary = groupState 5} {afterFirst = groupState 6} {beforeSecond = groupState 6}
  {afterSecond = groupAfterSecond twoRootsNormalized} {last = groupEnd twoRootsNormalized}
  groupBase groupReady groupNoSecondRelease (gRoot4 groupFixtureChecks) (RetireEmpty (groupState 6))
  (groupSecondCheck twoRootsNormalized) (groupSuffixRun twoRootsNormalized) (MkRootCatalogEntry 6 5 (anchorComponent False))
  (replace {p = Elem (MkRootCatalogEntry 6 5 (anchorComponent False))} (sym (groupCatalog observed)) (There Here))
  (snd (groupForcedWitnesses observed))
  where
    0 observed : GroupForcing Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) groupReachedTrail
      (MkRootCatalogEntry 5 4 (anchorComponent True)) (MkRootCatalogEntry 6 5 (anchorComponent False)) 5
    observed = groupForcingFromRelease {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {seed = 4} {later = 5} {owner = 0}
      {firstComp = anchorComponent True} {nextComp = anchorComponent False} groupBase groupReady groupNoSecondRelease
      (gRoot4 groupFixtureChecks) (RetireEmpty (groupState 6)) (groupSecondCheck twoRootsNormalized) (groupSuffixRun twoRootsNormalized)
