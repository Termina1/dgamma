module DGamma.L2R21GroupFixture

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

%default total
%unbound_implicits off

||| The selected episode executes a real nonempty program and its tagged
||| step licenses the release child's actual registration from a fresh name.
public export
birthProgramComponent : Component Bool (\key => Unit) Unit String
birthProgramComponent = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil)
  [MkStepEffect (Just 7) (\_, local => Right (local, id)) witness]
  where
    0 witness : {auto keyEq : DecEq Bool} ->
      (caps : DepValues Bool (\key => Unit) []) ->
      (before, after : LocalState Bool (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      (undo : LocalState Bool (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil) ->
        LocalState Bool (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      Right {a = String} (before, id) = Right (after, undo) ->
      normalizeLocal (MkCoeffectSpec [] UniqueNil) before = before ->
      undo (normalizeLocal (MkCoeffectSpec [] UniqueNil) after) = before
    witness caps before _ _ Refl canonical = canonical

||| This host has a singleton child catalog (all tags name the same child
||| component). Only dependency-free components are ranked; an emitter has
||| rank zero, and the empty child program has rank one.
public export
birthProtocol : RegistrationProtocol Bool (\key => Unit) Unit String
birthProtocol = MkRegistrationProtocol (\_ => Just (anchorComponent True)) rank emitOrder noDependency
  where
    rank : Component Bool (\key => Unit) Unit String -> Maybe Nat
    rank (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) = Nothing
    rank (MkComponent (MkCoeffectSpec [] _) _ []) = Just 1
    rank (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) = Just 0
    0 emitterRank : (parent : Component Bool (\key => Unit) Unit String) ->
      (step : StepEffect Bool (\key => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (r : Nat) -> (0 inProgram : Elem step (componentProgram parent)) -> (0 ranked : rank parent = Just r) -> 0 = r
    emitterRank (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ _ _ ranked = absurd (nothingIsNotJust ranked)
    emitterRank (MkComponent (MkCoeffectSpec [] _) _ []) _ _ inProgram _ = absurd inProgram
    emitterRank (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) _ _ _ ranked = justInjective ranked
    0 emitOrder : (parent, child : Component Bool (\key => Unit) Unit String) ->
      (step : StepEffect Bool (\key => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (tag, p, c : Nat) -> Elem step (componentProgram parent) -> rank parent = Just p -> rank child = Just c ->
      registrationYieldTag step = Just tag -> Just (anchorComponent True) = Just child -> LT p c
    emitOrder parent child step tag p c inProgram ranked childRanked _ fromCatalog =
      replace {p = \r => LT p r} (justInjective (trans (cong rank (justInjective fromCatalog)) childRanked))
        (replace {p = \r => LT r 1} (emitterRank parent step p inProgram ranked) (LTESucc LTEZero))
    0 noDependency : (provider, consumer : Component Bool (\key => Unit) Unit String) ->
      (p, c : Nat) -> rank provider = Just p -> rank consumer = Just c -> (wanted : Bool) ->
      Elem wanted (dependencies (componentProvisions provider)) -> Elem wanted (dependencies (componentDependencies consumer)) -> LT p c
    noDependency _ (MkComponent (MkCoeffectSpec [] _) _ _) _ _ _ _ _ _ needed = absurd needed
    noDependency _ (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ _ _ ranked _ _ _ = absurd (nothingIsNotJust ranked)

||| Operation-built snapshots. Initially actor0 is a child of owner6, while
||| its own children 2 and 3 declare no keys. Child1 does not yet exist.
||| No advertised transition is justified merely by this snapshot table.
public export
groupState : Nat -> SystemState Nat Bool (\key => Unit) Unit String
groupState = choose
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber birthProgramComponent (ChildOf 6)
    emptyChild : Fiber Nat Bool (\key => Unit) Unit String
    emptyChild = freshFiber (smallComponent False) (ChildOf 0)
    released : Fiber Nat Bool (\key => Unit) Unit String
    released = freshFiber (anchorComponent True) (ChildOf 0)
    initial : SystemState Nat Bool (\key => Unit) Unit String
    initial = MkSystemState () (insertBinding @{fst fixtureDictionaries} 0 base
      (insertBinding @{fst fixtureDictionaries} 2 emptyChild (insertBinding @{fst fixtureDictionaries} 3 emptyChild
        (insertBinding @{fst fixtureDictionaries} 6 (freshFiber (smallComponent False) Root) emptyContext Refl) Refl) Refl) Refl)
    opened : SystemState Nat Bool (\key => Unit) Unit String
    opened = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 0
      (setFiberLifecycle base (Reloading (componentProgram birthProgramComponent) id EmptyView)) (registry initial))
    spawned : SystemState Nat Bool (\key => Unit) Unit String
    spawned = MkSystemState () (insertBinding @{fst fixtureDictionaries} 1 released (registry opened) Refl)
    finished : SystemState Nat Bool (\key => Unit) Unit String
    finished = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 0
      (setFiberRuntime base (restrictOwnedPreservingOrder @{snd fixtureDictionaries}
        (componentProvisions birthProgramComponent) (ownedValues (fiberTable base))) (Active (pushLocalUndo @{snd fixtureDictionaries}
        (componentProvisions birthProgramComponent) id id) EmptyView)) (registry spawned))
    retiredOne : SystemState Nat Bool (\key => Unit) Unit String
    retiredOne = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 1 (retireFiber released) (registry finished))
    removed : SystemState Nat Bool (\key => Unit) Unit String
    removed = MkSystemState () (deleteBinding @{fst fixtureDictionaries} 1 (registry retiredOne))
    firstRoot : SystemState Nat Bool (\key => Unit) Unit String
    firstRoot = MkSystemState () (insertBinding @{fst fixtureDictionaries} 4 (freshFiber (anchorComponent True) Root) (registry removed) Refl)
    retiredTwo : SystemState Nat Bool (\key => Unit) Unit String
    retiredTwo = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 2 (retireFiber emptyChild) (registry firstRoot))
    retiredThree : SystemState Nat Bool (\key => Unit) Unit String
    retiredThree = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 3 (retireFiber emptyChild) (registry retiredTwo))
    secondRoot : SystemState Nat Bool (\key => Unit) Unit String
    secondRoot = MkSystemState () (insertBinding @{fst fixtureDictionaries} 5 (freshFiber (anchorComponent False) Root) (registry retiredThree) Refl)
    choose : Nat -> SystemState Nat Bool (\key => Unit) Unit String
    choose 0 = initial
    choose 1 = opened
    choose 2 = spawned
    choose 3 = finished
    choose 4 = retiredOne
    choose 5 = removed
    choose 6 = firstRoot
    choose 7 = retiredTwo
    choose 8 = retiredThree
    choose _ = secondRoot

public export
record GroupFixtureChecks where
  constructor MkGroupFixtureChecks
  0 gValid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (groupState 0) = True
  0 gBegin : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 0) (groupState 0) = Just (LBeginTag, groupState 1)
  0 gSpawn : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 1 (ChildOf 0) (anchorComponent True)) (groupState 1) = Just (OInsertTag, groupState 2)
  0 gFinish : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 0) (groupState 2) = Just (LFinishTag, groupState 3)
  0 gRetire1 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 1) (groupState 3) = Just (ORetireTag, groupState 4)
  0 gRemove1 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (groupState 4) = Just (ORemoveTag, groupState 5)
  0 gRoot4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 4 Root (anchorComponent True)) (groupState 5) = Just (OInsertTag, groupState 6)
  0 gRetire2 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 2) (groupState 6) = Just (ORetireTag, groupState 7)
  0 gRetire3 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORetire 3) (groupState 7) = Just (ORetireTag, groupState 8)
  0 gRoot5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 5 Root (anchorComponent False)) (groupState 8) = Just (OInsertTag, groupState 9)

public export
0 groupFixtureChecks : GroupFixtureChecks
groupFixtureChecks = MkGroupFixtureChecks Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl

||| The source carries a live, genuinely nonempty program and its exact
||| captured accumulator/view. The child component is the catalog result.
public export
0 groupRealYield : ParentRegistrationYield birthProtocol (fst fixtureDictionaries) 0 (anchorComponent True) (groupState 1)
groupRealYield = MkParentRegistrationYield
  (setFiberLifecycle (freshFiber birthProgramComponent (ChildOf 6))
    (Reloading (componentProgram birthProgramComponent) id EmptyView)) Refl
  (head (componentProgram birthProgramComponent)) [] id EmptyView Refl Here 0 1 Refl Refl 7 Refl Refl

||| Begin0 is a child's own lifecycle (parent6); its own hosted Child1 is
||| generated in the same core, and its actual last ORemove releases True.
public export
0 groupReleaseEpisode : ReleaseEpisode Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (anchorComponent True) (groupState 0) (groupState 5)
groupReleaseEpisode = MkReleaseEpisode (groupState 0) (groupState 1) (groupState 4) NoTransitions
  (MkBeginStep (gBegin groupFixtureChecks))
  (MoreTransitions spawn (MoreTransitions finish (MoreTransitions retire NoTransitions)))
  1 (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) True (gRemove1 groupFixtureChecks) NoLifecycleByEnd
  (ExtendedYieldedRegistrationStep spawn (MoreTransitions finish (MoreTransitions retire NoTransitions)) Refl
    (ExtendedLifecycleStep finish (MoreTransitions retire NoTransitions) Refl Refl
      (ExtendedChildRetireStep retire NoTransitions 1 (freshFiber (anchorComponent True) (ChildOf 0))
        Refl Refl Refl ExtendedLifecycleEnd)))
  (EarlierLifeThere spawn (EarlierLifeHere finish (MoreTransitions retire NoTransitions) Refl Refl))
  (InstalledStep (OInsert 1 (ChildOf 0) (anchorComponent True)) OInsertTag (gSpawn groupFixtureChecks) _ Refl
    (InstalledStep (LAdvance 0) LFinishTag (gFinish groupFixtureChecks) _ Refl
      (InstalledStep (ORetire 1) ORetireTag (gRetire1 groupFixtureChecks) NoTransitions Refl (InstalledEnd Refl))))
  Refl Refl Here Here
  where
    0 spawn : Transition (groupState 1) (groupState 2)
    spawn = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 1 (ChildOf 0) (anchorComponent True))
      OInsertTag (gSpawn groupFixtureChecks)
    0 finish : Transition (groupState 2) (groupState 3)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 0) LFinishTag (gFinish groupFixtureChecks)
    0 retire : Transition (groupState 3) (groupState 4)
    retire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 1) ORetireTag (gRetire1 groupFixtureChecks)

||| Reify exactly the source episode. No availability data are chosen.
public export
0 groupBase : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit)
  (episodePrefixTrace groupReleaseEpisode)
groupBase = reify (episodePrefixTrace groupReleaseEpisode)
  where
    0 reify : {first, last : SystemState Nat Bool (\key => Unit) Unit String} -> (trace : Transitions first last) ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace
    reify {first} NoTransitions = DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first
    reify {first} (MoreTransitions step rest) = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first step rest (reify rest)

||| Only the actual ORemove1 at slot 4 releases True in the prefix.
public export
0 groupReady : ReleaseCompletePrefix Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (anchorComponent True) groupBase
groupReady = MkReleaseCompletePrefix 4 Refl Refl [Refl, Refl, Refl, Refl, Refl] scanned Refl Refl
  where
    0 scanned : (bound : Nat) -> (0 afterPrefix : LTE 5 bound) ->
      scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 bound groupBase = [4]
    scanned (S (S (S (S (S bound))))) afterPrefix = Refl
    scanned 4 (LTESucc (LTESucc (LTESucc (LTESucc tooShort)))) = absurd tooShort
    scanned 3 (LTESucc (LTESucc (LTESucc tooShort))) = absurd tooShort
    scanned 2 (LTESucc (LTESucc tooShort)) = absurd tooShort
    scanned 1 (LTESucc tooShort) = absurd tooShort
    scanned 0 tooShort = absurd tooShort

||| Root5's nonempty declaration [False] is disjoint from the released
||| child and Root4's [True]. It inherits the cut solely by order.
public export
0 groupNoSecondRelease : (bound : Nat) ->
  scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 bound groupBase = []
groupNoSecondRelease (S (S (S (S (S bound))))) = Refl
groupNoSecondRelease 4 = Refl
groupNoSecondRelease 3 = Refl
groupNoSecondRelease 2 = Refl
groupNoSecondRelease 1 = Refl
groupNoSecondRelease 0 = Refl

||| Real source Retire2 and Retire3 after Root4 but before Root5. They are
||| foreign to Root5 and do not touch either root's declared provision.
public export
0 groupSourceRun : (trace : Transitions (groupState 6) (groupState 8) **
  RetireSpine (fst fixtureDictionaries) (snd fixtureDictionaries) 5 0 2 trace)
groupSourceRun = (_ ** RetireSnoc (RetireSnoc (RetireEmpty (groupState 6)) retireTwo) retireThree)
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber (smallComponent False) (ChildOf 0)
    0 notOwner : Not (the Nat 0 = 5)
    notOwner Refl impossible
    0 notTwo : Not (the Nat 2 = 5)
    notTwo Refl impossible
    0 notThree : Not (the Nat 3 = 5)
    notThree Refl impossible
    0 retireTwo : ForeignRetire Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 5 0
      (groupState 6) (groupState 7)
    retireTwo = MkForeignRetire {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
      {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {root = 5} {owner = 0}
      {source = groupState 6} {target = groupState 7} 2 base Refl Refl notOwner notTwo Refl (gRetire2 groupFixtureChecks)
    0 retireThree : ForeignRetire Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 5 0
      (groupState 7) (groupState 8)
    retireThree = MkForeignRetire {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
      {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {root = 5} {owner = 0}
      {source = groupState 7} {target = groupState 8} 3 base Refl Refl notOwner notThree Refl (gRetire3 groupFixtureChecks)

||| Exercise the actual finite normalizer, not a pair of supplied squares.
||| The first birth stays at 5; the second moves over the two checked Retires.
public export
0 twoRootsNormalized : GroupNormalization Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 4 5 0 (anchorComponent True) (anchorComponent False) 2
  groupBase (gRoot4 groupFixtureChecks)
  (groupSchedule {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {seed = 4} {later = 5} {owner = 0}
    {firstComp = anchorComponent True} {nextComp = anchorComponent False}
    groupBase (gRoot4 groupFixtureChecks) (snd groupSourceRun) (gRoot5 groupFixtureChecks) (RetireEmpty (groupState 9)))
twoRootsNormalized = straightenOrderedBirths (fst fixtureDictionaries) (snd fixtureDictionaries) 4 5 0
  (anchorComponent True) (anchorComponent False) groupBase groupReady groupNoSecondRelease
  (gRoot4 groupFixtureChecks) (snd groupSourceRun) (gRoot5 groupFixtureChecks) (RetireEmpty (groupState 9))

||| The actual reached release-ending episode gets both root births at the
||| same anchor, at physical slots 5 and 6. The replayed Retires are outside.
public export
0 reachedOrderedGroup : PlacedBundle Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
  (groupSchedule {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {seed = 4} {later = 5} {owner = 0}
    {firstComp = anchorComponent True} {nextComp = anchorComponent False}
    groupBase (gRoot4 groupFixtureChecks) (RetireEmpty (groupState 6)) (groupSecondCheck twoRootsNormalized)
    (groupSuffixRun twoRootsNormalized)) 5
reachedOrderedGroup = groupTerminalPlaced groupReleaseEpisode groupReady groupNoSecondRelease twoRootsNormalized Refl
