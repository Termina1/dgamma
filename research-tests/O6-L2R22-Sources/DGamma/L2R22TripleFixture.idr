module DGamma.L2R22TripleFixture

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
import DGamma.L2R22ArbitraryGroup

%default total
%unbound_implicits off

||| Three distinct native declaration keys; names and keys are both Nat.
public export
triDictionaries : (DecEq Nat, DecEq Nat)
triDictionaries = (%search, %search)

public export
triLeaf : Maybe Nat -> Component Nat (\key => Unit) Unit String
triLeaf Nothing = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil) []
triLeaf (Just provision) = MkComponent (MkCoeffectSpec [] UniqueNil)
  (MkCoeffectSpec [provision] (UniqueCons (\member => uninhabited member) UniqueNil)) []

||| The selected episode executes a real nonempty program and its tagged
||| step licenses the release child's actual registration from a fresh name.
public export
triHost : Component Nat (\key => Unit) Unit String
triHost = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil)
  [MkStepEffect (Just 7) (\_, local => Right (local, id)) witness]
  where
    0 witness : {auto keyEq : DecEq Nat} ->
      (caps : DepValues Nat (\key => Unit) []) ->
      (before, after : LocalState Nat (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      (undo : LocalState Nat (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil) ->
        LocalState Nat (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      Right {a = String} (before, id) = Right (after, undo) ->
      normalizeLocal (MkCoeffectSpec [] UniqueNil) before = before ->
      undo (normalizeLocal (MkCoeffectSpec [] UniqueNil) after) = before
    witness caps before _ _ Refl canonical = canonical

||| This host has a singleton child catalog (all tags name the same child
||| component). Only dependency-free components are ranked; an emitter has
||| rank zero, and the empty child program has rank one.
public export
triProtocol : RegistrationProtocol Nat (\key => Unit) Unit String
triProtocol = MkRegistrationProtocol (\_ => Just (triLeaf (Just 0))) rank emitOrder noDependency
  where
    rank : Component Nat (\key => Unit) Unit String -> Maybe Nat
    rank (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) = Nothing
    rank (MkComponent (MkCoeffectSpec [] _) _ []) = Just 1
    rank (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) = Just 0
    0 emitterRank : (parent : Component Nat (\key => Unit) Unit String) ->
      (step : StepEffect Nat (\key => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (r : Nat) -> (0 inProgram : Elem step (componentProgram parent)) -> (0 ranked : rank parent = Just r) -> 0 = r
    emitterRank (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ _ _ ranked = absurd (nothingIsNotJust ranked)
    emitterRank (MkComponent (MkCoeffectSpec [] _) _ []) _ _ inProgram _ = absurd inProgram
    emitterRank (MkComponent (MkCoeffectSpec [] _) _ (_ :: _)) _ _ _ ranked = justInjective ranked
    0 emitOrder : (parent, child : Component Nat (\key => Unit) Unit String) ->
      (step : StepEffect Nat (\key => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (tag, p, c : Nat) -> Elem step (componentProgram parent) -> rank parent = Just p -> rank child = Just c ->
      registrationYieldTag step = Just tag -> Just (triLeaf (Just 0)) = Just child -> LT p c
    emitOrder parent child step tag p c inProgram ranked childRanked _ fromCatalog =
      replace {p = \r => LT p r} (justInjective (trans (cong rank (justInjective fromCatalog)) childRanked))
        (replace {p = \r => LT r 1} (emitterRank parent step p inProgram ranked) (LTESucc LTEZero))
    0 noDependency : (provider, consumer : Component Nat (\key => Unit) Unit String) ->
      (p, c : Nat) -> rank provider = Just p -> rank consumer = Just c -> (wanted : Nat) ->
      Elem wanted (dependencies (componentProvisions provider)) -> Elem wanted (dependencies (componentDependencies consumer)) -> LT p c
    noDependency _ (MkComponent (MkCoeffectSpec [] _) _ _) _ _ _ _ _ _ needed = absurd needed
    noDependency _ (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) _ _ _ ranked _ _ _ = absurd (nothingIsNotJust ranked)

||| Operation-built snapshots. Initially actor0 is a child of owner6, while
||| its own children 2 and 3 declare no keys. Child1 does not yet exist.
||| No advertised transition is justified merely by this snapshot table.
public export
triState : Nat -> SystemState Nat Nat (\key => Unit) Unit String
triState = choose
  where
    base : Fiber Nat Nat (\key => Unit) Unit String
    base = freshFiber triHost (ChildOf 6)
    emptyChild : Fiber Nat Nat (\key => Unit) Unit String
    emptyChild = freshFiber (triLeaf Nothing) (ChildOf 0)
    released : Fiber Nat Nat (\key => Unit) Unit String
    released = freshFiber (triLeaf (Just 0)) (ChildOf 0)
    initial : SystemState Nat Nat (\key => Unit) Unit String
    initial = MkSystemState () (insertBinding @{fst triDictionaries} 0 base
      (insertBinding @{fst triDictionaries} 2 emptyChild (insertBinding @{fst triDictionaries} 3 emptyChild
        (insertBinding @{fst triDictionaries} 6 (freshFiber (triLeaf Nothing) Root) emptyContext Refl) Refl) Refl) Refl)
    opened : SystemState Nat Nat (\key => Unit) Unit String
    opened = MkSystemState () (replaceBinding @{fst triDictionaries} 0
      (setFiberLifecycle base (Reloading (componentProgram triHost) id EmptyView)) (registry initial))
    spawned : SystemState Nat Nat (\key => Unit) Unit String
    spawned = MkSystemState () (insertBinding @{fst triDictionaries} 1 released (registry opened) Refl)
    finished : SystemState Nat Nat (\key => Unit) Unit String
    finished = MkSystemState () (replaceBinding @{fst triDictionaries} 0
      (setFiberRuntime base (restrictOwnedPreservingOrder @{snd triDictionaries}
        (componentProvisions triHost) (ownedValues (fiberTable base))) (Active (pushLocalUndo @{snd triDictionaries}
        (componentProvisions triHost) id id) EmptyView)) (registry spawned))
    retiredOne : SystemState Nat Nat (\key => Unit) Unit String
    retiredOne = MkSystemState () (replaceBinding @{fst triDictionaries} 1 (retireFiber released) (registry finished))
    removed : SystemState Nat Nat (\key => Unit) Unit String
    removed = MkSystemState () (deleteBinding @{fst triDictionaries} 1 (registry retiredOne))
    firstRoot : SystemState Nat Nat (\key => Unit) Unit String
    firstRoot = MkSystemState () (insertBinding @{fst triDictionaries} 4 (freshFiber (triLeaf (Just 0)) Root) (registry removed) Refl)
    retiredTwo : SystemState Nat Nat (\key => Unit) Unit String
    retiredTwo = MkSystemState () (replaceBinding @{fst triDictionaries} 2 (retireFiber emptyChild) (registry firstRoot))
    secondRoot : SystemState Nat Nat (\key => Unit) Unit String
    secondRoot = MkSystemState () (insertBinding @{fst triDictionaries} 5 (freshFiber (triLeaf (Just 1)) Root) (registry retiredTwo) Refl)
    retiredThree : SystemState Nat Nat (\key => Unit) Unit String
    retiredThree = MkSystemState () (replaceBinding @{fst triDictionaries} 3 (retireFiber emptyChild) (registry secondRoot))
    thirdRoot : SystemState Nat Nat (\key => Unit) Unit String
    thirdRoot = MkSystemState () (insertBinding @{fst triDictionaries} 7 (freshFiber (triLeaf (Just 2)) Root) (registry retiredThree) Refl)
    secondEarly : SystemState Nat Nat (\key => Unit) Unit String
    secondEarly = MkSystemState () (insertBinding @{fst triDictionaries} 5 (freshFiber (triLeaf (Just 1)) Root) (registry firstRoot) Refl)
    thirdEarly : SystemState Nat Nat (\key => Unit) Unit String
    thirdEarly = MkSystemState () (insertBinding @{fst triDictionaries} 7 (freshFiber (triLeaf (Just 2)) Root) (registry secondEarly) Refl)
    tailTwo : SystemState Nat Nat (\key => Unit) Unit String
    tailTwo = MkSystemState () (replaceBinding @{fst triDictionaries} 2 (retireFiber emptyChild) (registry thirdEarly))
    tailThree : SystemState Nat Nat (\key => Unit) Unit String
    tailThree = MkSystemState () (replaceBinding @{fst triDictionaries} 3 (retireFiber emptyChild) (registry tailTwo))
    choose : Nat -> SystemState Nat Nat (\key => Unit) Unit String
    choose 0 = initial
    choose 1 = opened
    choose 2 = spawned
    choose 3 = finished
    choose 4 = retiredOne
    choose 5 = removed
    choose 6 = firstRoot
    choose 7 = retiredTwo
    choose 8 = secondRoot
    choose 9 = retiredThree
    choose 11 = secondEarly
    choose 12 = thirdEarly
    choose 13 = tailTwo
    choose 14 = tailThree
    choose _ = thirdRoot

public export
record TriChecks where
  constructor MkTriChecks
  0 gValid : registryWellFormed @{fst triDictionaries} @{snd triDictionaries} (triState 0) = True
  0 gBegin : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries} (LBegin 0) (triState 0) = Just (LBeginTag, triState 1)
  0 gSpawn : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries}
    (OInsert 1 (ChildOf 0) (triLeaf (Just 0))) (triState 1) = Just (OInsertTag, triState 2)
  0 gFinish : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries} (LAdvance 0) (triState 2) = Just (LFinishTag, triState 3)
  0 gRetire1 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries} (ORetire 1) (triState 3) = Just (ORetireTag, triState 4)
  0 gRemove1 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries} (ORemove 1) (triState 4) = Just (ORemoveTag, triState 5)
  0 gRoot4 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries}
    (OInsert 4 Root (triLeaf (Just 0))) (triState 5) = Just (OInsertTag, triState 6)
  0 gRetire2 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries} (ORetire 2) (triState 6) = Just (ORetireTag, triState 7)
  0 gRoot5 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries}
    (OInsert 5 Root (triLeaf (Just 1))) (triState 7) = Just (OInsertTag, triState 8)
  0 gRetire3 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries} (ORetire 3) (triState 8) = Just (ORetireTag, triState 9)
  0 gRoot7 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries}
    (OInsert 7 Root (triLeaf (Just 2))) (triState 9) = Just (OInsertTag, triState 10)
  0 gEarly5 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries}
    (OInsert 5 Root (triLeaf (Just 1))) (triState 6) = Just (OInsertTag, triState 11)
  0 gEarly7 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries}
    (OInsert 7 Root (triLeaf (Just 2))) (triState 11) = Just (OInsertTag, triState 12)
  0 gTail2 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries} (ORetire 2) (triState 12) = Just (ORetireTag, triState 13)
  0 gTail3 : checkedApplyAction @{fst triDictionaries} @{snd triDictionaries} (ORetire 3) (triState 13) = Just (ORetireTag, triState 14)

public export
0 triChecks : TriChecks
triChecks = MkTriChecks Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl

||| The source carries a live, genuinely nonempty program and its exact
||| captured accumulator/view. The child component is the catalog result.
public export
0 triRealYield : ParentRegistrationYield triProtocol (fst triDictionaries) 0 (triLeaf (Just 0)) (triState 1)
triRealYield = MkParentRegistrationYield
  (setFiberLifecycle (freshFiber triHost (ChildOf 6))
    (Reloading (componentProgram triHost) id EmptyView)) Refl
  (head (componentProgram triHost)) [] id EmptyView Refl Here 0 1 Refl Refl 7 Refl Refl
