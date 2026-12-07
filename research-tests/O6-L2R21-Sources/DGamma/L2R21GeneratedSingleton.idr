module DGamma.L2R21GeneratedSingleton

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

import DGamma.L2R21GroupFixture

%default total
%unbound_implicits off


||| Original source from the new prefix. No collected target or later
||| successful availability is stored here, only the checked actual source.
public export
record GeneratedSingletonSource where
  constructor MkGeneratedSingletonSource
  generatedBeforeLateRoot, generatedAfterLateRoot : SystemState Nat Bool (\key => Unit) Unit String
  generatedOldTrace : Transitions (groupState 5) generatedBeforeLateRoot
  generatedOldSpine : RetireSpine (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0 2 generatedOldTrace
  0 generatedLateRoot : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 4 Root (anchorComponent True)) generatedBeforeLateRoot = Just (OInsertTag, generatedAfterLateRoot)

||| Two native Retires before the old Root4, with completely native source
||| lookup, validation, and disjointness. Child1 was born in the fixed prefix.
public export
0 generatedSingletonSource : GeneratedSingletonSource
generatedSingletonSource = MkGeneratedSingletonSource lastRetired lateEnd _
  (RetireSnoc (RetireSnoc (RetireEmpty (groupState 5)) retireTwo) retireThree) Refl
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber (smallComponent False) (ChildOf 0)
    retiredTwo : SystemState Nat Bool (\key => Unit) Unit String
    retiredTwo = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 2 (retireFiber base) (registry (groupState 5)))
    lastRetired : SystemState Nat Bool (\key => Unit) Unit String
    lastRetired = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 3 (retireFiber base) (registry retiredTwo))
    lateEnd : SystemState Nat Bool (\key => Unit) Unit String
    lateEnd = MkSystemState () (insertBinding @{fst fixtureDictionaries} 4 (freshFiber (anchorComponent True) Root) (registry lastRetired) Refl)
    0 ownerDifferent : Not (the Nat 0 = 4)
    ownerDifferent Refl impossible
    0 twoDifferent : Not (the Nat 2 = 4)
    twoDifferent Refl impossible
    0 threeDifferent : Not (the Nat 3 = 4)
    threeDifferent Refl impossible
    0 retireTwo : ForeignRetire Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0 (groupState 5) retiredTwo
    retireTwo = MkForeignRetire {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
      {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {root = 4} {owner = 0}
      {source = groupState 5} {target = retiredTwo} 2 base Refl Refl ownerDifferent twoDifferent Refl Refl
    0 retireThree : ForeignRetire Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0 retiredTwo lastRetired
    retireThree = MkForeignRetire {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
      {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {root = 4} {owner = 0}
      {source = retiredTwo} {target = lastRetired} 3 base Refl Refl ownerDifferent threeDifferent Refl Refl

||| The unchanged R20 producer on the new generated-child release domain.
public export
0 generatedSingletonNormal : RetireNormalization Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0 (anchorComponent True) 2 groupBase
  (retireRootSchedule {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {root = 4} {owner = 0} {component = anchorComponent True}
    groupBase (generatedOldSpine generatedSingletonSource) (generatedLateRoot generatedSingletonSource)
    (RetireEmpty (generatedAfterLateRoot generatedSingletonSource)))
generatedSingletonNormal = straightenReleaseRetireRun (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0 (anchorComponent True)
  groupBase groupReady (generatedOldSpine generatedSingletonSource) (generatedLateRoot generatedSingletonSource)
  (RetireEmpty (generatedAfterLateRoot generatedSingletonSource))

||| Real attached terminal on the newly reached trace: old birth at 7,
||| placed at 5, immediately after the generated child's checked Remove1.
public export
0 generatedPlacedAtFive : PlacedBundle Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
  (retireRootSchedule {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {root = 4} {owner = 0} {component = anchorComponent True}
    groupBase (RetireEmpty (groupState 5)) (terminalRootCheck generatedSingletonNormal) (terminalRetireRun generatedSingletonNormal)) 5
generatedPlacedAtFive = retireTerminalPlaced {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
  {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {root = 4} {actor = 0} {component = anchorComponent True} {n = 2}
  {initial = groupState 0} {boundary = groupState 5} {oldEnd = generatedAfterLateRoot generatedSingletonSource}
  groupReleaseEpisode {base = groupBase} groupReady generatedSingletonNormal Refl

||| The actual source block and exact original suffix; Root4 is not yet a
||| member of this body. Both checked retirements remain in its original gap.
public export
0 generatedOriginalBlock : LocatedOpenEpisodeBlockAttached Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
  (snd fixtureDictionaries) 0 (appendTransitions (episodePrefixTrace groupReleaseEpisode)
    (appendTransitions (generatedOldTrace generatedSingletonSource)
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
        OInsertTag (generatedLateRoot generatedSingletonSource)) NoTransitions)))
generatedOriginalBlock = originalReleaseBlock groupReleaseEpisode suffix
  (NoLifecycleByStep _ _ (\life, _ => absurd life)
    (NoLifecycleByStep _ _ (\life, _ => absurd life)
      (NoLifecycleByStep _ _ (\life, _ => absurd life) NoLifecycleByEnd))) Refl
  where
    0 suffix : Transitions (groupState 5) (generatedAfterLateRoot generatedSingletonSource)
    suffix = appendTransitions (generatedOldTrace generatedSingletonSource)
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
        OInsertTag (generatedLateRoot generatedSingletonSource)) NoTransitions)

||| Concrete locations in the original trace: generated Child1, authentic
||| child-actor0 Life, local Remove1, then two native Retires before Root4.
public export
0 generatedOriginalPositions :
  (nativeActionAt 1 (appendTransitions (episodePrefixTrace groupReleaseEpisode) (attachedAfter generatedOriginalBlock)) =
      Just (OInsert 1 (ChildOf 0) (anchorComponent True)),
   nativeActionAt 2 (appendTransitions (episodePrefixTrace groupReleaseEpisode) (attachedAfter generatedOriginalBlock)) = Just (LAdvance 0),
   nativeActionAt 4 (appendTransitions (episodePrefixTrace groupReleaseEpisode) (attachedAfter generatedOriginalBlock)) = Just (ORemove 1),
   nativeActionAt 5 (appendTransitions (episodePrefixTrace groupReleaseEpisode) (attachedAfter generatedOriginalBlock)) = Just (ORetire 2),
   nativeActionAt 6 (appendTransitions (episodePrefixTrace groupReleaseEpisode) (attachedAfter generatedOriginalBlock)) = Just (ORetire 3),
   nativeActionAt 7 (appendTransitions (episodePrefixTrace groupReleaseEpisode) (attachedAfter generatedOriginalBlock)) =
      Just (OInsert 4 Root (anchorComponent True)))
generatedOriginalPositions = (Refl, Refl, Refl, Refl, Refl, Refl)

||| The prefix itself is protocol-disciplined for any already disciplined
||| literal continuation. At the child insertion the real selected program
||| is Reloading, then its actual child is retired before parent recovery.
export
0 generatedPrefixDiscipline : {last : SystemState Nat Bool (\key => Unit) Unit String} -> (suffix : Transitions (groupState 5) last) ->
  (0 rest : RegistrationDiscipline birthProtocol (fst fixtureDictionaries) suffix) ->
  RegistrationDiscipline birthProtocol (fst fixtureDictionaries) (appendTransitions (episodePrefixTrace groupReleaseEpisode) suffix)
generatedPrefixDiscipline suffix rest = RegistrationDisciplineStep begin _ ()
  (RegistrationDisciplineStep spawn _ (groupRealYield,
    ChildRetiredBeforeParent (ChildRetiresLater finish _ notRecovery (ChildRetiresNow retire _ Refl)))
    (RegistrationDisciplineStep finish _ () (RegistrationDisciplineStep retire _ ()
      (RegistrationDisciplineStep (releaseEdge groupReleaseEpisode) suffix () rest))))
  where
    0 begin : Transition (groupState 0) (groupState 1)
    begin = beginTransition (checkedBegin groupReleaseEpisode)
    0 spawn : Transition (groupState 1) (groupState 2)
    spawn = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 1 (ChildOf 0) (anchorComponent True))
      OInsertTag (gSpawn groupFixtureChecks)
    0 finish : Transition (groupState 2) (groupState 3)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 0) LFinishTag (gFinish groupFixtureChecks)
    0 retire : Transition (groupState 3) (groupState 4)
    retire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 1) ORetireTag (gRetire1 groupFixtureChecks)
    0 notRecovery : ParentRecoveryStep 0 finish -> Void
    notRecovery (ParentLeaves Refl) impossible
    notRecovery (ParentDivertsBefore Refl) impossible
    notRecovery (ParentDivertsAfter exact Refl) impossible
    notRecovery (ParentRaises exact Refl) impossible

||| Native Retires contribute no new registration provenance obligations.
||| Preserve the proof at each *actual* source while extending its suffix.
export
0 retireDisciplineBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} -> {n : Nat} ->
  {first, boundary, last : SystemState name key value world error} -> {pre : Transitions first boundary} ->
  (protocol : RegistrationProtocol key value world error) ->
  (run : RetireSpine nameEq keyEq root owner n pre) -> (tail : Transitions boundary last) ->
  (0 rest : RegistrationDiscipline protocol nameEq tail) ->
  RegistrationDiscipline protocol nameEq (appendTransitions pre tail)
retireDisciplineBefore protocol (RetireEmpty _) tail rest = rest
retireDisciplineBefore protocol (RetireSnoc {pre = earlierTrace} earlier latest) tail rest =
  rewrite appendTransitionsAssociative earlierTrace (MoreTransitions (foreignRetireEdge latest) NoTransitions) tail in
  retireDisciplineBefore protocol earlier (MoreTransitions (foreignRetireEdge latest) tail)
    (RegistrationDisciplineStep (foreignRetireEdge latest) tail () rest)

||| Two complete disciplined executions for the same nonempty tagged
||| prefix: original delayed root and actual attained attach-first normal.
||| The initial actor/spare pool remains seeded, not reached from empty.
public export
0 generatedBothDisciplined :
  (RegistrationDiscipline birthProtocol (fst fixtureDictionaries)
    (appendTransitions (episodePrefixTrace groupReleaseEpisode) (appendTransitions (generatedOldTrace generatedSingletonSource)
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
        OInsertTag (generatedLateRoot generatedSingletonSource)) NoTransitions))),
   RegistrationDiscipline birthProtocol (fst fixtureDictionaries)
    (appendTransitions (episodePrefixTrace groupReleaseEpisode)
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
        OInsertTag (terminalRootCheck generatedSingletonNormal)) (terminalRetireTrace generatedSingletonNormal))))
generatedBothDisciplined =
  (generatedPrefixDiscipline _ (retireDisciplineBefore birthProtocol (generatedOldSpine generatedSingletonSource)
    (MoreTransitions late NoTransitions) (RegistrationDisciplineStep late NoTransitions (1 ** Refl) RegistrationDisciplineEnd)),
   generatedPrefixDiscipline _ (RegistrationDisciplineStep early (terminalRetireTrace generatedSingletonNormal) (1 ** Refl)
     (replace {p = RegistrationDiscipline birthProtocol (fst fixtureDictionaries)}
       (trimEmpty (terminalRetireTrace generatedSingletonNormal))
       (retireDisciplineBefore birthProtocol (terminalRetireRun generatedSingletonNormal) NoTransitions RegistrationDisciplineEnd))))
  where
    0 late : Transition (generatedBeforeLateRoot generatedSingletonSource) (generatedAfterLateRoot generatedSingletonSource)
    late = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag
      (generatedLateRoot generatedSingletonSource)
    0 early : Transition (groupState 5) (terminalRootAfter generatedSingletonNormal)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag
      (terminalRootCheck generatedSingletonNormal)
    0 trimEmpty : {first, last : SystemState Nat Bool (\key => Unit) Unit String} -> (steps : Transitions first last) ->
      appendTransitions steps NoTransitions = steps
    trimEmpty NoTransitions = Refl
    trimEmpty (MoreTransitions step rest) = cong (MoreTransitions step) (trimEmpty rest)

||| The strict earlier lifecycle is real, and the actor who executes it
||| is itself ChildOf6. It is not a claimed L-step by the removed Child1.
public export
0 generatedStrictChildLife :
  (life : LocatedActionOccurrence (LAdvance 0) (releaseCore groupReleaseEpisode) **
    (LT (locatedActionOrdinal life) (locatedActionOrdinal
      (DGamma.L2R3Attached.AttachedRelease.releaseOccurrence (episodeLocalRelease groupReleaseEpisode))),
     (fiber : Fiber Nat Bool (\key => Unit) Unit String **
       (lookupFiber @{fst fixtureDictionaries} 0 (registry (actionBeforeState life)) = Just fiber, fiberParent fiber = ChildOf 6))))
generatedStrictChildLife =
  (MkLocatedActionOccurrence (groupState 2) (groupState 3) (MoreTransitions spawn NoTransitions) finish
    (MoreTransitions retire (MoreTransitions (releaseEdge groupReleaseEpisode) NoTransitions)) Refl Refl **
      (LTESucc (LTESucc LTEZero), (actorFiber ** (Refl, Refl))))
  where
    actorFiber : Fiber Nat Bool (\key => Unit) Unit String
    actorFiber = setFiberLifecycle (freshFiber birthProgramComponent (ChildOf 6))
      (Reloading (componentProgram birthProgramComponent) id EmptyView)
    0 spawn : Transition (groupState 1) (groupState 2)
    spawn = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 1 (ChildOf 0) (anchorComponent True))
      OInsertTag (gSpawn groupFixtureChecks)
    0 finish : Transition (groupState 2) (groupState 3)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 0) LFinishTag (gFinish groupFixtureChecks)
    0 retire : Transition (groupState 3) (groupState 4)
    retire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 1) ORetireTag (gRetire1 groupFixtureChecks)
