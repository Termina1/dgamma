module DGamma.CP5ReachedPruning

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP5CanonicalStableSibling
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5L3R1InertEndpoint
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R23BirthDisposition
import DGamma.CP5L3R23ClassifyLiveOrigin
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23CurrentNativeBirth
import DGamma.CP5L3R23ScanPhysicalBirth
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R26ClosingCutDiscardMember
import DGamma.CP5L3R23DispositionForOrigin
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5O20ChainCurrentDisappearanceSpike
import DGamma.CP5O20DiscardedBirthOriginSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5ReachedEmptyRows
import DGamma.CP5ReachedEndpointEffects
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5SupportedBirthCoverageSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Both directions of the generated scanner's actual closure classification.
||| The converse comes from its paired scan, not from an endpoint equation.
public export
record ReachedPruneScan
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) {first, final : SystemState name key value world error}
  (trace : Transitions first final) (index : RegistrationIndexState name)
  (events : List (RegistrationEvent name key world error value)) where
  constructor MkReachedPruneScan
  0 reachedBirthScan : O20NativeActivationScan nameEq Z emptyRegistrationIndex trace index events
  0 classInScanner : (stamp : RegistrationGeneration name) ->
    DeletedGenerationClassification name key world error value nameEq trace stamp ->
    Elem stamp (indexedDeletedGenerations index)

public export
closingNames : {name : Type} -> RegistrationIndexState name -> List name
closingNames index = map generationName (indexedDeletedGenerations index)

0 namedMember : {name : Type} -> {stamps : List (RegistrationGeneration name)} ->
  {actor : name} -> Elem actor (map generationName stamps) ->
  (stamp : RegistrationGeneration name ** (generationName stamp = actor, Elem stamp stamps))
namedMember {stamps = stamp :: _} Here = (stamp ** (Refl, Here))
namedMember {stamps = _ :: _} (There later) = case namedMember later of
  (stamp ** (owner, found)) => (stamp ** (owner, There found))

0 classifiedRetired : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, final : SystemState name key value world error} -> {trace : Transitions first final} ->
  (physical : ReachedTapeData nameEq keyEq protocol trace) ->
  (stamp : RegistrationGeneration name) ->
  DeletedGenerationClassification name key world error value nameEq trace stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} (generationName stamp) (registry final) = Just cell ->
  retired cell = True
classifiedRetired {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol} {trace} physical stamp
    (MkDeletedGenerationClassification parent component
      (MkLocatedGeneratedRegistration before afterState earlier edge later action exact) _ closes) cell found =
  inspect (retired cell) Refl
  where
    0 inspect : (flag : Bool) -> retired cell = flag -> retired cell = True
    inspect True isTrue = isTrue
    inspect False isFalse = void (nonretiredEndpointRejectsRetirement name key world error value nameEq keyEq trace
      (reachedAligned physical) (reachedEmpty0 physical) (reachedFresh physical) (generationName stamp) cell found isFalse
      (locatedClosingBirthHasRetirement name key world error value nameEq keyEq protocol trace
        (reachedAligned physical) (reachedDiscipline physical) (generationName stamp) parent component
        (MkLocatedActionOccurrence before afterState earlier edge later action exact) closes))

0 closedDormancy : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, final : SystemState name key value world error} -> {trace : Transitions first final} ->
  ReachedTapeData nameEq keyEq protocol trace ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan nameEq trace index events ->
  (actor : name) -> Elem actor (closingNames index) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry final) = Just cell -> DormantForPruning cell
closedDormancy {name} {key} {world} {error} {value} {nameEq} {keyEq} {final} {trace} physical {index} {events} scan actor pending cell found =
  case namedMember {stamps = indexedDeletedGenerations index} pending of
    (stamp ** (owner, member)) => make (classifiedRetired physical stamp
      (o20DiscardedOriginClassified name key world error value nameEq trace stamp
        (o20NativeDiscardedOrigin name key world error value nameEq Z emptyRegistrationIndex trace index events
          (reachedBirthScan scan) stamp member)) cell
      (replace {p = \n => lookupFiber @{nameEq} n (registry final) = Just cell} (sym owner) found))
  where
    0 dormant : (row : Fiber name key value world error) -> retired row = True ->
      fiberLifecycle row = Inactive Nothing -> bindings (ownedValues (fiberTable row)) = [] -> DormantForPruning row
    dormant (MkFiber component parent True table (Inactive Nothing)) Refl Refl empty = Dormant component parent table empty

    0 make : retired cell = True -> DormantForPruning cell
    make retiredTrue =
      let 0 stopped = quietInactive nameEq keyEq final (reachedQuiet physical) actor
            (trans (sym (reachedSupportActive physical actor))
              (DGamma.CP5L3R1InertEndpoint.l3r1WithdrawnFiberUnsupported name key world error value nameEq keyEq final actor cell found retiredTrue)) in
      dormant cell retiredTrue
        (l3r1WithdrawnFiberCleanInactive nameEq final (reachedHealthy physical) actor cell found
          (trans (sym (installedAtFound nameEq actor final cell found)) stopped))
        (trans (sym (cong bindings (projectedActorTable nameEq actor final cell found)))
          (reachedInactiveEntriesFromEmpty nameEq keyEq actor trace (reachedEmpty0 physical)
            (reachedAligned physical) (reachedSilent physical) stopped))

0 keptInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  InstalledTrace name key world error value nameEq keyEq actor tape -> installedAt @{nameEq} actor final = True
keptInstalled (InstalledEnd live) = live
keptInstalled (InstalledStep _ _ _ _ _ rest) = keptInstalled rest

0 namesInclude : {name : Type} -> {stamp : RegistrationGeneration name} -> {stamps : List (RegistrationGeneration name)} ->
  Elem stamp stamps -> Elem (generationName stamp) (map generationName stamps)
namesInclude Here = Here
namesInclude (There later) = There (namesInclude later)

0 closedChildren : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, final : SystemState name key value world error} -> {trace : Transitions first final} ->
  ReachedTapeData nameEq keyEq protocol trace ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan nameEq trace index events ->
  RegistryParentRanksIncrease protocol nameEq final ->
  (actor : name) -> Elem actor (closingNames index) -> (child : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} child (registry final) = Just cell -> fiberParent cell = ChildOf actor -> Elem child (closingNames index)
closedChildren {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol} {final} {trace}
    physical {index} {events} scan parents actor chosen child cell found links =
  case l3r23NativeGenerationProjection (reachedBirthScan scan) of
    (endSite ** stamps) => case currentDomainFromEmptyScan name key world error value nameEq keyEq trace endSite
        (indexedLiveGenerations index) stamps (reachedAligned physical) (reachedEmpty0 physical) child cell found of
      (stamp ** tracked) => case currentBirthAtPrefixMetadata name key world error value nameEq keyEq trace trace NoTransitions
          (currentBirthTraceAppendEmpty name key world error value trace) (reachedAligned physical) (reachedEmpty0 physical)
          (reachedFresh physical) child stamp (l3r23CurrentNativeBirth (reachedBirthScan scan) child stamp tracked) cell found of
        (birth ** _) => case l3r23ScanPhysicalBirth (reachedBirthScan scan) child actor (fiberComponent cell) (locatedActionOrdinal birth)
            (trans (rawClosingActionAtLocated name key world error value trace _ birth)
              (cong (Just . (\p => OInsert child p (fiberComponent cell))) links)) of
          Right closed => namesInclude (l3r26ClosingCutDiscardMember (reachedBirthScan scan) closed)
          Left (event ** (inWord, _, parent, _, _)) => void (opposes
            (parentFiber (parents actor child cell found links)) (parentFound (parents actor child cell found links))
            (closedDormancy physical scan actor chosen (parentFiber (parents actor child cell found links))
              (parentFound (parents actor child cell found links)))
            (replace {p = \n => installedAt @{nameEq} n final = True} parent
              (keptInstalled (retainedPostBirthInstalled nameEq keyEq protocol (reachedAligned physical) (reachedDiscipline physical)
                (l3r22LocateRetainedCut (reachedBirthScan scan) event inWord)))))
  where
    0 opposes : (row : Fiber name key value world error) ->
      lookupFiber @{nameEq} actor (registry final) = Just row -> DormantForPruning row -> installedAt @{nameEq} actor final = True -> Void
    opposes (MkFiber component parent True table (Inactive Nothing)) atParent (Dormant component parent table _) installedThere =
      uninhabited (trans (sym (installedAtFound nameEq actor final (MkFiber component parent True table (Inactive Nothing)) atParent)) installedThere)

0 closingRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  SystemState name key value world error -> name -> Nat
closingRank nameEq protocol state actor = maybe Z (maybe Z id . registrationRank protocol . fiberComponent)
  (lookupFiber @{nameEq} actor (registry state))

0 closingRankRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  (state : SystemState name key value world error) -> (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just cell ->
  (rank : Nat) -> registrationRank protocol (fiberComponent cell) = Just rank -> closingRank nameEq protocol state actor = rank
closingRankRead nameEq protocol state actor cell found rank ranked = rewrite found in rewrite ranked in Refl

0 closingRankEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  (state : SystemState name key value world error) -> RegistryParentRanksIncrease protocol nameEq state ->
  (actor, child : name) -> (parent, cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry state) = Just parent ->
  lookupFiber @{nameEq} child (registry state) = Just cell ->
  fiberParent cell = ChildOf actor -> LT (closingRank nameEq protocol state actor) (closingRank nameEq protocol state child)
closingRankEdge nameEq protocol state ordered actor child _ cell _ atChild owns =
  case ordered actor child cell atChild owns of
    MkParentRankWitness actual found parentRank childRank parentRanked childRanked lower =>
      rewrite closingRankRead nameEq protocol state actor actual found parentRank parentRanked in
      rewrite closingRankRead nameEq protocol state child cell atChild childRank childRanked in lower

||| Execute the physical Lemma-57 leaf removals selected by the original
||| birth classifier. Already removed historical births contribute no step;
||| no retained dormant entry or merely unsupported root can be withdrawn.
export
0 reachedClosingPruning : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, final : SystemState name key value world error} -> {trace : Transitions first final} ->
  ReachedTapeData nameEq keyEq protocol trace ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan nameEq trace index events ->
  PrunedRegistry name key world error value nameEq (closingNames index) (closingNames index) (registry final)
reachedClosingPruning {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol} {final} {trace} physical {index} scan =
  pruneVestigial (closingRank nameEq protocol final) (closingNames index) (registry final)
    (MkPruningRoster (closedDormancy physical scan) (closedChildren physical scan ordered)
      (closingRankEdge nameEq protocol final ordered))
  where
    0 ordered : RegistryParentRanksIncrease protocol nameEq final
    ordered = reachedRegistryParentRanksIncrease protocol nameEq keyEq (reachedEmptyWitness physical)
      (registrationDisciplineProvenance protocol nameEq trace (reachedDiscipline physical))

0 closedWithdrawal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, final : SystemState name key value world error} -> {trace : Transitions first final} ->
  (physical : ReachedTapeData nameEq keyEq protocol trace) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan nameEq trace index events ->
  (pruning : PrunedRegistry name key world error value nameEq (closingNames index) (closingNames index) (registry final)) ->
  (actor : name) -> Elem actor (closingNames index) ->
  WithdrawnNameResult nameEq actor final (MkSystemState (worldState final) (prunedRegistry pruning))
closedWithdrawal {name} {key} {world} {error} {value} {nameEq} {final} physical scan pruning actor pending =
  observe (lookupFiber @{nameEq} actor (registry final)) Refl
  where
    0 result : Type
    result = WithdrawnNameResult nameEq actor final (MkSystemState (worldState final) (prunedRegistry pruning))

    0 give : (row : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry final) = Just row ->
      DormantForPruning row -> result
    give (MkFiber component parent True table (Inactive Nothing)) found (Dormant component parent table empty) =
      VestigialNameWithdrawn _ found Refl Refl empty (prunedMissing pruning actor pending)

    0 observe : (row : Maybe (Fiber name key value world error)) -> lookupFiber @{nameEq} actor (registry final) = row -> result
    observe Nothing absent = NameAlreadyAbsent absent (prunedMissing pruning actor pending)
    observe (Just row) found = give row found (closedDormancy physical scan actor pending row found)

0 lookupRowsCong : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (source, target : SystemState name key value world error) -> (actor : name) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry source) = lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry target) ->
  bindings (effectTables (projectEffectState @{nameEq} source) actor) =
  bindings (effectTables (projectEffectState @{nameEq} target) actor)
lookupRowsCong {name} {key} {value} {world} {error} nameEq source target actor same =
  observe (lookupFiber @{nameEq} actor (registry source)) Refl
  where
    0 observe : (cell : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry source) = cell ->
      bindings (effectTables (projectEffectState @{nameEq} source) actor) =
      bindings (effectTables (projectEffectState @{nameEq} target) actor)
    observe Nothing found = rewrite found in rewrite trans (sym same) found in Refl
    observe (Just cell) found = trans (cong bindings (projectedActorTable nameEq actor source cell found))
      (sym (cong bindings (projectedActorTable nameEq actor target cell (trans (sym same) found))))

||| Read exact native endpoint data of the certified leaf-pruning alone.
||| The generation list is the scanner's scope, not an arbitrary omission.
public export
0 reachedPruningEndpoint : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, final : SystemState name key value world error} -> {trace : Transitions first final} ->
  (physical : ReachedTapeData nameEq keyEq protocol trace) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : ReachedPruneScan nameEq trace index events) ->
  (pruning : PrunedRegistry name key world error value nameEq (closingNames index) (closingNames index) (registry final)) ->
  CanonicalEndpointRelation name key world error value nameEq keyEq final
    (MkSystemState (worldState final) (prunedRegistry pruning))
reachedPruningEndpoint {name} {key} {world} {error} {value} {nameEq} {keyEq} {final} physical {index} scan pruning =
  MkCanonicalEndpointRelation (closingNames index) (indexedDeletedGenerations index)
    (MkEffectStateRelated Refl rows) controls (closedWithdrawal physical scan pruning) stampFor
  where
    0 stampFor : (actor : name) -> Elem actor (closingNames index) ->
      (birth : Nat ** Elem (MkRegistrationGeneration actor birth) (indexedDeletedGenerations index))
    stampFor actor pending = case namedMember {stamps = indexedDeletedGenerations index} pending of
      (MkRegistrationGeneration _ birth ** (Refl, found)) => (birth ** found)

    0 controls : ControlEquivalentOutside nameEq (closingNames index) final (MkSystemState (worldState final) (prunedRegistry pruning))
    controls actor outside = rewrite pruningLookupOutside (pruningSteps pruning) actor outside in
      fiberControlMaybeReflexive (lookupFiber @{nameEq} actor (registry final))

    0 rowAt : (state : SystemState name key value world error) -> (actor : name) -> List (Binding key value)
    rowAt state actor = bindings (effectTables (projectEffectState @{nameEq} state) actor)

    0 absentRow : (state : SystemState name key value world error) -> (actor : name) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state) = Nothing -> rowAt state actor = []
    absentRow state actor missing = rewrite missing in Refl

    0 rows : (actor : name) -> rowAt final actor = rowAt (MkSystemState (worldState final) (prunedRegistry pruning)) actor
    rows actor = case isElem @{nameEq} actor (closingNames index) of
      No kept => lookupRowsCong nameEq final (MkSystemState (worldState final) (prunedRegistry pruning)) actor
        (sym (pruningLookupOutside (pruningSteps pruning) actor kept))
      Yes pending => case closedWithdrawal physical scan pruning actor pending of
        NameAlreadyAbsent left right => trans (absentRow final actor left) (sym (absentRow _ actor right))
        VestigialNameWithdrawn cell found _ _ empty right => trans
          (trans (cong bindings (projectedActorTable nameEq actor final cell found)) empty)
          (sym (absentRow _ actor right))
