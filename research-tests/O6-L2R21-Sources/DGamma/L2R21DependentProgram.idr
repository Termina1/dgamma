module DGamma.L2R21DependentProgram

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


import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15OperationSnapshots
import DGamma.L2R20DependentFixture
import DGamma.L2R20DependentLifecycle

%default total
%unbound_implicits off

||| The dependency key is genuine: True carries a Bool, False carries Nat.
||| No cast turns the provider's committed value into the other key's data.
public export
ProgramValue : Bool -> Type
ProgramValue True = Bool
ProgramValue False = Nat

||| The provider value decides whether the world flips. The emitted undo
||| captures that exact value; it is not the R20 identity accumulator.
public export
observingComponent : Component Bool ProgramValue Bool String
observingComponent = MkComponent trueDependency (MkCoeffectSpec [] UniqueNil)
  [MkStepEffect (Just 7) run witness]
  where
    flipObserved : Bool -> LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil) ->
      LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)
    flipObserved False local = local
    flipObserved True (MkLocalState ambient table) = MkLocalState (not ambient) table
    run : DepValues Bool ProgramValue [True] -> LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil) ->
      Either String (LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil),
        LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil) -> LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil))
    run (OneDepValue observed NoDepValues) local = Right (flipObserved observed local, flipObserved observed)
    0 commutes : {auto keyEq : DecEq Bool} -> (observed : Bool) ->
      (local : LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)) ->
      normalizeLocal (MkCoeffectSpec [] UniqueNil) (flipObserved observed local) =
        flipObserved observed (normalizeLocal (MkCoeffectSpec [] UniqueNil) local)
    commutes False local = Refl
    commutes True (MkLocalState ambient table) = Refl
    0 twice : (observed : Bool) -> (local : LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)) ->
      flipObserved observed (flipObserved observed local) = local
    twice False local = Refl
    twice True (MkLocalState False table) = Refl
    twice True (MkLocalState True table) = Refl
    0 witness : {auto keyEq : DecEq Bool} -> (caps : DepValues Bool ProgramValue [True]) ->
      (before, after : LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)) ->
      (undo : LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil) -> LocalState Bool ProgramValue Bool (MkCoeffectSpec [] UniqueNil)) ->
      run caps before = Right (after, undo) -> normalizeLocal (MkCoeffectSpec [] UniqueNil) before = before ->
      undo (normalizeLocal (MkCoeffectSpec [] UniqueNil) after) = before
    witness (OneDepValue observed NoDepValues) before _ _ Refl canonical =
      trans (cong (flipObserved observed) (commutes observed before))
        (trans (twice observed (normalizeLocal (MkCoeffectSpec [] UniqueNil) before)) canonical)

public export
programLeaf : Maybe Bool -> Component Bool ProgramValue Bool String
programLeaf Nothing = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil) []
programLeaf (Just key) = MkComponent (MkCoeffectSpec [] UniqueNil)
  (MkCoeffectSpec [key] (UniqueCons (\none => uninhabited none) UniqueNil)) []

||| Static admissibility classes for this fixture's checked, finite host.
||| A dependent consumer is ranked above the only eligible True provider;
||| an emitter can never be one of the empty-program rank-two leaves.
public export
data ProgramRankClass : List Bool -> List Bool -> Bool -> Nat -> Type where
  RankTrueProvider : {empty : Bool} -> ProgramRankClass [] [True] empty 0
  RankTrueConsumer : {empty : Bool} -> ProgramRankClass [True] [] empty 1
  RankFalseLeaf : ProgramRankClass [] [False] True 2
  RankNeutralLeaf : ProgramRankClass [] [] True 2

public export
classifyProgram : (deps, provisions : List Bool) -> (empty : Bool) ->
  Maybe (rank : Nat ** ProgramRankClass deps provisions empty rank)
classifyProgram [] [True] empty = Just (0 ** RankTrueProvider)
classifyProgram [True] [] empty = Just (1 ** RankTrueConsumer)
classifyProgram [] [False] True = Just (2 ** RankFalseLeaf)
classifyProgram [] [] True = Just (2 ** RankNeutralLeaf)
classifyProgram _ _ _ = Nothing

||| Register precisely the False/Nat child. The rank laws are proved for
||| every component admitted by this host, not just for the chosen runs.
public export
observingProtocol : RegistrationProtocol Bool ProgramValue Bool String
observingProtocol = MkRegistrationProtocol (\_ => Just (programLeaf (Just False))) rank increase precedence
  where
    ranks : (component : Component Bool ProgramValue Bool String) ->
      Maybe (r : Nat ** ProgramRankClass (dependencies (componentDependencies component))
        (dependencies (componentProvisions component)) (null (componentProgram component)) r)
    ranks component = classifyProgram (dependencies (componentDependencies component))
      (dependencies (componentProvisions component)) (null (componentProgram component))
    rank : Component Bool ProgramValue Bool String -> Maybe Nat
    rank component = map fst (ranks component)
    0 decode : {deps, provisions : List Bool} -> {empty : Bool} -> {r : Nat} ->
      (actual : Maybe (n : Nat ** ProgramRankClass deps provisions empty n)) ->
      (0 eq : map fst actual = Just r) -> ProgramRankClass deps provisions empty r
    decode Nothing eq = absurd (nothingIsNotJust eq)
    decode (Just (_ ** certificate)) eq = replace {p = ProgramRankClass deps provisions empty} (justInjective eq) certificate
    0 emitter : {deps, provisions : List Bool} -> {a : Type} -> {item : a} -> {r : Nat} ->
      (items : List a) -> (0 member : Elem item items) -> ProgramRankClass deps provisions (null items) r -> LT r 2
    emitter items member RankTrueProvider = LTESucc LTEZero
    emitter items member RankTrueConsumer = LTESucc (LTESucc LTEZero)
    emitter [] member RankFalseLeaf = absurd member
    emitter [] member RankNeutralLeaf = absurd member
    emitter (_ :: _) member RankFalseLeaf impossible
    emitter (_ :: _) member RankNeutralLeaf impossible
    0 increase : (parent, child : Component Bool ProgramValue Bool String) ->
      (step : StepEffect Bool ProgramValue Bool String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (tag, p, c : Nat) -> Elem step (componentProgram parent) -> rank parent = Just p -> rank child = Just c ->
      registrationYieldTag step = Just tag -> Just (programLeaf (Just False)) = Just child -> LT p c
    increase parent child step tag p c inProgram ranked childRanked _ fromCatalog =
      replace {p = \r => LT p r} (justInjective (trans (cong rank (justInjective fromCatalog)) childRanked))
        (emitter (componentProgram parent) inProgram (decode (ranks parent) ranked))
    0 precedes : {pd, pp, cd, cp : List Bool} -> {pe, ce : Bool} -> {p, c : Nat} ->
      (provider : ProgramRankClass pd pp pe p) -> (consumer : ProgramRankClass cd cp ce c) ->
      (wanted : Bool) -> (0 supplies : Elem wanted pp) -> (0 consumes : Elem wanted cd) -> LT p c
    precedes provider RankTrueProvider wanted supplies consumes = absurd consumes
    precedes provider RankFalseLeaf wanted supplies consumes = absurd consumes
    precedes provider RankNeutralLeaf wanted supplies consumes = absurd consumes
    precedes provider RankTrueConsumer wanted supplies consumes = atConsumer provider supplies consumes
      where
        0 onlyKey : {x, y : Bool} -> Elem x [y] -> x = y
        onlyKey Here = Refl
        onlyKey (There none) = absurd none
        0 atConsumer : {dp, produces : List Bool} -> {empt : Bool} -> {r : Nat} ->
          ProgramRankClass dp produces empt r -> (0 supplies : Elem wanted produces) -> (0 consumes : Elem wanted [True]) -> LT r 1
        atConsumer RankTrueProvider _ _ = LTESucc LTEZero
        atConsumer RankTrueConsumer none _ = absurd none
        atConsumer RankNeutralLeaf none _ = absurd none
        atConsumer RankFalseLeaf supplies consumes = absurd (trans (sym (onlyKey supplies)) (onlyKey consumes))
    0 precedence : (provider, consumer : Component Bool ProgramValue Bool String) ->
      (p, c : Nat) -> rank provider = Just p -> rank consumer = Just c -> (wanted : Bool) ->
      Elem wanted (dependencies (componentProvisions provider)) -> Elem wanted (dependencies (componentDependencies consumer)) -> LT p c
    precedence provider consumer p c pRank cRank wanted supplies consumes =
      precedes (decode (ranks provider) pRank) (decode (ranks consumer) cRank) wanted supplies consumes

||| The Begin and Finish payloads use the same captured provider view.
||| The latter is calculated by running the one effect on the actual
||| committed Bool; it retains the resulting inverse and confined table.
public export
observingPayload : Bool -> Fiber Nat Bool ProgramValue Bool String
observingPayload False = setFiberLifecycle (freshFiber observingComponent Root)
  (Reloading (componentProgram observingComponent) id (ProviderView 0 EmptyView))
observingPayload True = finish (runStepEffect (head (componentProgram observingComponent))
  (OneDepValue True NoDepValues) (MkLocalState False
    (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (componentProvisions observingComponent)
      (ownedValues (fiberTable (freshFiber {name = Nat} observingComponent Root))))))
  where
    finish : Either String (LocalState Bool ProgramValue Bool (componentProvisions observingComponent),
      LocalState Bool ProgramValue Bool (componentProvisions observingComponent) ->
      LocalState Bool ProgramValue Bool (componentProvisions observingComponent)) -> Fiber Nat Bool ProgramValue Bool String
    finish (Left issue) = setFiberLifecycle (freshFiber observingComponent Root)
      (Unloading id (ProviderView 0 EmptyView) (Just issue))
    finish (Right (local, undo)) = setFiberRuntime (freshFiber observingComponent Root) (localTable local)
      (Active (pushLocalUndo @{snd fixtureDictionaries} (componentProvisions observingComponent) id undo) (ProviderView 0 EmptyView))

||| Literal update-built snapshots for the two native runs. The moved
||| foreign root is neutral; the new child declares the unused False key.
public export
programState : Bool -> Nat -> SystemState Nat Bool ProgramValue Bool String
programState = choose
  where
    provider : Fiber Nat Bool ProgramValue Bool String
    provider = MkFiber (programLeaf (Just True)) Root False
      (MkOwnedTable (insertBinding @{snd fixtureDictionaries} True True emptyContext Refl) (\key, found => found))
      (Active id EmptyView)
    oldProvider : SystemState Nat Bool ProgramValue Bool String
    oldProvider = MkSystemState False (insertBinding @{fst fixtureDictionaries} 0 provider emptyContext Refl)
    subject : SystemState Nat Bool ProgramValue Bool String
    subject = MkSystemState False (insertBinding @{fst fixtureDictionaries} 2
      (freshFiber observingComponent Root) (registry oldProvider) Refl)
    foreignAdded : SystemState Nat Bool ProgramValue Bool String
    foreignAdded = MkSystemState False (insertBinding @{fst fixtureDictionaries} 5
      (freshFiber (programLeaf Nothing) Root) (registry subject) Refl)
    before : Bool -> SystemState Nat Bool ProgramValue Bool String
    before False = subject
    before True = foreignAdded
    begun : Bool -> SystemState Nat Bool ProgramValue Bool String
    begun early = MkSystemState False (replaceBinding @{fst fixtureDictionaries} 2 (observingPayload False) (registry (before early)))
    spawned : Bool -> SystemState Nat Bool ProgramValue Bool String
    spawned False = MkSystemState False (insertBinding @{fst fixtureDictionaries} 3
      (freshFiber (programLeaf (Just False)) (ChildOf 2)) (registry (begun False)) Refl)
    spawned True = MkSystemState False (insertBinding @{fst fixtureDictionaries} 3
      (freshFiber (programLeaf (Just False)) (ChildOf 2)) (registry (begun True)) Refl)
    finished : Bool -> SystemState Nat Bool ProgramValue Bool String
    finished early = MkSystemState True (replaceBinding @{fst fixtureDictionaries} 2 (observingPayload True) (registry (spawned early)))
    oldLate : SystemState Nat Bool ProgramValue Bool String
    oldLate = MkSystemState True (insertBinding @{fst fixtureDictionaries} 5
      (freshFiber (programLeaf Nothing) Root) (registry (finished False)) Refl)
    choose : Bool -> Nat -> SystemState Nat Bool ProgramValue Bool String
    choose _ 0 = oldProvider
    choose _ 1 = subject
    choose early 2 = before early
    choose early 3 = begun early
    choose early 4 = spawned early
    choose early 5 = finished early
    choose False _ = oldLate
    choose True _ = finished True

public export
record ProgramPacketChecks where
  constructor MkProgramPacketChecks
  0 validProviderInput : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (programState False 0) = True
  0 subjectInserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 2 Root observingComponent) (programState False 0) = Just (OInsertTag, programState False 1)
  0 foreignEarly : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 5 Root (programLeaf Nothing)) (programState False 1) = Just (OInsertTag, programState True 2)
  0 foreignLate : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 5 Root (programLeaf Nothing)) (programState False 5) = Just (OInsertTag, programState False 6)
  0 programBegin : (early : Bool) -> checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LBegin 2) (programState early 2) = Just (LBeginTag, programState early 3)
  0 programChild : (early : Bool) -> checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 3 (ChildOf 2) (programLeaf (Just False))) (programState early 3) = Just (OInsertTag, programState early 4)
  0 programFinish : (early : Bool) -> checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (LAdvance 2) (programState early 4) = Just (LFinishTag, programState early 5)

||| The complete native packet checks, including successful allocation and
||| nonempty L-Finish on both paths from the same provider environment.
public export
0 observingChecks : ProgramPacketChecks
observingChecks = MkProgramPacketChecks Refl Refl Refl Refl begin spawn finish
  where
    0 begin : (early : Bool) -> checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LBegin 2) (programState early 2) = Just (LBeginTag, programState early 3)
    begin False = Refl
    begin True = Refl
    0 spawn : (early : Bool) -> checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert 3 (ChildOf 2) (programLeaf (Just False))) (programState early 3) = Just (OInsertTag, programState early 4)
    spawn False = Refl
    spawn True = Refl
    0 finish : (early : Bool) -> checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LAdvance 2) (programState early 4) = Just (LFinishTag, programState early 5)
    finish False = Refl
    finish True = Refl

||| Both native allocations are licensed by the actual subject at the
||| tagged step and retain its provider-indexed committed view.
public export
0 observingYield : (early : Bool) -> ParentRegistrationYield observingProtocol (fst fixtureDictionaries)
  2 (programLeaf (Just False)) (programState early 3)
observingYield early = make (programState early 3) (found early)
  where
    0 found : (onRight : Bool) -> lookupFiber @{fst fixtureDictionaries} 2 (registry (programState onRight 3)) = Just (observingPayload False)
    found False = Refl
    found True = Refl
    0 make : (source : SystemState Nat Bool ProgramValue Bool String) ->
      (0 present : lookupFiber @{fst fixtureDictionaries} 2 (registry source) = Just (observingPayload False)) ->
      ParentRegistrationYield observingProtocol (fst fixtureDictionaries) 2 (programLeaf (Just False)) source
    make source present = MkParentRegistrationYield (observingPayload False) present
      (head (componentProgram observingComponent)) [] id (ProviderView 0 EmptyView) Refl Here 1 2 Refl Refl 7 Refl Refl

||| Derive L-Finish's actual dependency input through the checked child
||| insertion. The retained view still names provider0; its True payload
||| is Boolean True, not a reconstructed Unit or an untyped observation.
public export
0 observingCommittedValues : (early : Bool) ->
  (resolveView @{fst fixtureDictionaries} @{snd fixtureDictionaries} {value = ProgramValue} {world = Bool} {error = String}
      [True] (registry (programState early 4)) = Just (ProviderView 0 EmptyView),
   resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries} {value = ProgramValue} {world = Bool} {error = String}
      [True] (ProviderView 0 EmptyView) (registry (programState early 4)) = Just (OneDepValue True NoDepValues))
observingCommittedValues early =
  case checkedInsertKeepsDependencies (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (ChildOf 2)
    (programLeaf (Just False)) [True] (ProviderView 0 EmptyView) (programState early 3) (programState early 4)
    (programChild observingChecks early) of
    (views, values) => (trans views (fst (sourceObservation early)), trans values (snd (sourceObservation early)))
  where
    0 sourceObservation : (right : Bool) ->
      (resolveView @{fst fixtureDictionaries} @{snd fixtureDictionaries} {value = ProgramValue} {world = Bool} {error = String}
         [True] (registry (programState right 3)) = Just (ProviderView 0 EmptyView),
       resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries} {value = ProgramValue} {world = Bool} {error = String}
         [True] (ProviderView 0 EmptyView) (registry (programState right 3)) = Just (OneDepValue True NoDepValues))
    sourceObservation False = (Refl, Refl)
    sourceObservation True = (Refl, Refl)

||| Both physical replacement shapes, for either concrete packet leg.
||| No target shape is an input. Finish changes the ambient world and stores
||| the real typed inverse accumulator; the empty-program lemma is not used.
public export
0 observingLifecycleShapes : (early : Bool) ->
  (NativeActionShape Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
     (LBegin 2) (programState early 2) LBeginTag
     (MkRuntimeSnapshot False (replaceEntries @{fst fixtureDictionaries} 2 (observingPayload False) (bindings (registry (programState early 2))))),
   NativeActionShape Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
     (LAdvance 2) (programState early 4) LFinishTag
     (MkRuntimeSnapshot True (replaceEntries @{fst fixtureDictionaries} 2 (observingPayload True) (bindings (registry (programState early 4))))))
observingLifecycleShapes early =
  (MkNativeActionShape (programState early 3) (programBegin observingChecks early)
    (nativeReplaceSnapshot (fst fixtureDictionaries) 2 (observingPayload False) False (registry (programState early 2))),
   MkNativeActionShape (programState early 5) (programFinish observingChecks early)
    (nativeReplaceSnapshot (fst fixtureDictionaries) 2 (observingPayload True) True (registry (programState early 4))))

public export
0 observingPacket : (early : Bool) -> Transitions (programState early 2) (programState early 5)
observingPacket early = MoreTransitions
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (programBegin observingChecks early))
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 3 (ChildOf 2) (programLeaf (Just False)))
    OInsertTag (programChild observingChecks early))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (programFinish observingChecks early))
      NoTransitions))

||| The subject's actual birth is common. Root5 changes side relative to
||| the lifecycle+child packet, without changing its external-root order.
public export
0 observingRuns :
  (Transitions (programState False 0) (programState False 6),
   Transitions (programState False 0) (programState True 5))
observingRuns = (MoreTransitions initial (appendTransitions (observingPacket False) (MoreTransitions late NoTransitions)),
  MoreTransitions initial (MoreTransitions early (observingPacket True)))
  where
    0 initial : Transition (programState False 0) (programState False 1)
    initial = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 2 Root observingComponent) OInsertTag (subjectInserted observingChecks)
    0 early : Transition (programState False 1) (programState True 2)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) OInsertTag (foreignEarly observingChecks)
    0 late : Transition (programState False 5) (programState False 6)
    late = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) OInsertTag (foreignLate observingChecks)

||| Availability/freshness are about the actual child's allocation source,
||| not inferred from the fact that its parent's request is licensed.
public export
0 observingAllocation : (early : Bool) ->
  (lookupFiber {name = Nat} {key = Bool} {world = Bool} {error = String} {value = ProgramValue} @{fst fixtureDictionaries} 3 (registry (programState early 3)) = Nothing,
   DGamma.CP5AvailabilityAwarePlacement.rootDeclaredProvisionsFree Nat Bool Bool String ProgramValue
      (snd fixtureDictionaries) (programLeaf (Just False)) (programState early 3) = True,
   lookupFiber {name = Nat} {key = Bool} {world = Bool} {error = String} {value = ProgramValue} @{fst fixtureDictionaries} 3 (registry (programState early 4)) = Just (freshFiber (programLeaf (Just False)) (ChildOf 2)))
observingAllocation False = (Refl, Refl, Refl)
observingAllocation True = (Refl, Refl, Refl)

||| The moved foreign binding and provider lookups survive; both complete
||| native paths have equal ambient world and pointwise equal fiber lookups.
||| Ordered binding lists are not identified.
public export
0 observingEndpoint : RegistryExtensional Nat Bool Bool String ProgramValue (fst fixtureDictionaries)
  (programState False 6) (programState True 5)
observingEndpoint = MkRegistryExtensional Refl found
  where
    0 found : (wanted : Nat) -> lookupFiber {key = Bool} {value = ProgramValue} {world = Bool} {error = String}
      @{fst fixtureDictionaries} wanted (registry (programState False 6)) =
      lookupFiber @{fst fixtureDictionaries} wanted (registry (programState True 5))
    found 0 = Refl
    found 1 = Refl
    found 2 = Refl
    found 3 = Refl
    found 4 = Refl
    found 5 = Refl
    found (S (S (S (S (S (S other)))))) = Refl

||| Examine the actual installed undo, rather than an independently chosen
||| inverse. On the achieved True world it recovers False in both runs.
public export
0 observingRecoveredWorld : (early : Bool) ->
  (case lookupFiber {key = Bool} {value = ProgramValue} {world = Bool} {error = String} @{fst fixtureDictionaries} 2 (registry (programState early 5)) of
    Nothing => Nothing
    Just fiber => case fiberLifecycle fiber of
      Active accumulator _ => Just (localWorld (accumulator (MkLocalState (worldState (programState early 5)) (fiberTable fiber))))
      _ => Nothing) = Just False
observingRecoveredWorld False = Refl
observingRecoveredWorld True = Refl

||| Native full external-order evidence for the two complete runs. Child3
||| is internal by its actual ChildOf action, not silently equated as a root.
public export
0 observingSameExternal : SameExternalOrchestration (fst fixtureDictionaries) (fst observingRuns) (snd observingRuns)
observingSameExternal = MatchExternalInput (OInsert 2 Root observingComponent) subject _ (RootInsertStep Refl)
  subject _ (RootInsertStep Refl) Refl Refl
  (SkipLeftInternal (begin False) _ (internal (begin False) Refl)
    (SkipLeftInternal (child False) _ (internal (child False) Refl)
      (SkipLeftInternal (finish False) _ (internal (finish False) Refl)
        (MatchExternalInput (OInsert 5 Root (programLeaf Nothing)) late _ (RootInsertStep Refl)
          early _ (RootInsertStep Refl) Refl Refl
          (SkipRightInternal (begin True) _ (internal (begin True) Refl)
            (SkipRightInternal (child True) _ (internal (child True) Refl)
              (SkipRightInternal (finish True) _ (internal (finish True) Refl) SameExternalOrchestrationEnd)))))))
  where
    0 subject : Transition (programState False 0) (programState False 1)
    subject = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 2 Root observingComponent) OInsertTag (subjectInserted observingChecks)
    0 late : Transition (programState False 5) (programState False 6)
    late = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) OInsertTag (foreignLate observingChecks)
    0 early : Transition (programState False 1) (programState True 2)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) OInsertTag (foreignEarly observingChecks)
    0 begin : (right : Bool) -> Transition (programState right 2) (programState right 3)
    begin right = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (programBegin observingChecks right)
    0 child : (right : Bool) -> Transition (programState right 3) (programState right 4)
    child right = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 3 (ChildOf 2) (programLeaf (Just False)))
      OInsertTag (programChild observingChecks right)
    0 finish : (right : Bool) -> Transition (programState right 4) (programState right 5)
    finish right = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (programFinish observingChecks right)
    0 internal : {first, next : SystemState Nat Bool ProgramValue Bool String} -> (step : Transition first next) ->
      (0 observed : phaseActionOwner (fst fixtureDictionaries) first (transitionAction step) = Just 2) ->
      RootOrchestrationStep (fst fixtureDictionaries) step -> Void
    internal step observed role = absurd (trans (sym observed) (rootInputHasNoPhaseOwner (fst fixtureDictionaries) step role))

||| Native packet discipline links the live provider-bound request to the
||| actual child insertion. The exact Finish tag cannot be parent recovery.
export
0 observingPacketDiscipline : (early : Bool) ->
  {last : SystemState Nat Bool ProgramValue Bool String} -> (suffix : Transitions (programState early 5) last) ->
  (0 restDiscipline : RegistrationDiscipline observingProtocol (fst fixtureDictionaries) suffix) ->
  (0 noRecovery : NoParentRecovery 2 suffix) ->
  RegistrationDiscipline observingProtocol (fst fixtureDictionaries) (appendTransitions (observingPacket early) suffix)
observingPacketDiscipline early suffix restDiscipline noRecovery = RegistrationDisciplineStep begin
  (MoreTransitions child (MoreTransitions finish suffix)) ()
  (RegistrationDisciplineStep child (MoreTransitions finish suffix)
    (observingYield early, ParentDoesNotRecover (NoParentRecoveryStep finish suffix notRecovery noRecovery))
    (RegistrationDisciplineStep finish suffix () restDiscipline))
  where
    0 begin : Transition (programState early 2) (programState early 3)
    begin = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (programBegin observingChecks early)
    0 child : Transition (programState early 3) (programState early 4)
    child = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 3 (ChildOf 2) (programLeaf (Just False)))
      OInsertTag (programChild observingChecks early)
    0 finish : Transition (programState early 4) (programState early 5)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag (programFinish observingChecks early)
    0 notRecovery : ParentRecoveryStep 2 finish -> Void
    notRecovery (ParentLeaves Refl) impossible
    notRecovery (ParentDivertsBefore Refl) impossible
    notRecovery (ParentDivertsAfter exact Refl) impossible
    notRecovery (ParentRaises exact Refl) impossible

||| Complete registration discipline for the same two reached paths. This
||| still starts from a seeded active provider, not an empty-registry run.
public export
0 observingRunDiscipline :
  (RegistrationDiscipline observingProtocol (fst fixtureDictionaries) (fst observingRuns),
   RegistrationDiscipline observingProtocol (fst fixtureDictionaries) (snd observingRuns))
observingRunDiscipline =
  (RegistrationDisciplineStep subject _ (1 ** Refl)
    (observingPacketDiscipline False (MoreTransitions late NoTransitions)
      (RegistrationDisciplineStep late NoTransitions (2 ** Refl) RegistrationDisciplineEnd)
      (NoParentRecoveryStep late NoTransitions noRecovery NoParentRecoveryEnd)),
   RegistrationDisciplineStep subject _ (1 ** Refl)
     (RegistrationDisciplineStep early _ (2 ** Refl)
       (observingPacketDiscipline True NoTransitions RegistrationDisciplineEnd NoParentRecoveryEnd)))
  where
    0 subject : Transition (programState False 0) (programState False 1)
    subject = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 2 Root observingComponent) OInsertTag (subjectInserted observingChecks)
    0 late : Transition (programState False 5) (programState False 6)
    late = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) OInsertTag (foreignLate observingChecks)
    0 early : Transition (programState False 1) (programState True 2)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) OInsertTag (foreignEarly observingChecks)
    0 noRecovery : ParentRecoveryStep 2 late -> Void
    noRecovery (ParentLeaves Refl) impossible
    noRecovery (ParentDivertsBefore Refl) impossible
    noRecovery (ParentDivertsAfter Refl wrong) impossible
    noRecovery (ParentRaises Refl wrong) impossible
