module DGamma.CP5ExactScannedSeed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactProjectedAdvance
import DGamma.CP5ExactProjectedRows
import DGamma.CP5ExactSeedEndpoint
import DGamma.CP5ExactSeedPrefix
import DGamma.CP5ExactUniformNative
import DGamma.CP5ExactUniformSeed
import DGamma.CP5L3R61Forward
import DGamma.Effects
import DGamma.CP5ExactProjectSeed
import DGamma.CP5ExactProjectionFrameCases
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5O20WholeClosingJoinSpike
import DGamma.CP5ReachedEndpointEffects
import DGamma.CP5ReachedPruneInputs
import DGamma.CP5ReachedPruning
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 unloadLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (action : Action name key value world error) -> Dec (action = LUnload actor)
unloadLabel ne actor (LUnload other) = case decEq @{ne} other actor of
  Yes Refl => Yes Refl
  No different => No (\Refl => different Refl)
unloadLabel _ _ (OInsert _ _ _) = No (\Refl impossible)
unloadLabel _ _ (ORetire _) = No (\Refl impossible)
unloadLabel _ _ (ORemove _) = No (\Refl impossible)
unloadLabel _ _ (LBegin _) = No (\Refl impossible)
unloadLabel _ _ (LAdvance _) = No (\Refl impossible)
unloadLabel _ _ (LLeave _) = No (\Refl impossible)
unloadLabel _ _ (LDivert _) = No (\Refl impossible)

0 locateUnload : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {before, last : SystemState name key value world error} ->
  (tape : Transitions before last) -> Either (ActionOccurs (LUnload actor) tape) (NoParentUnload actor tape)
locateUnload ne actor NoTransitions = Right NoParentUnloadEnd
locateUnload ne actor (MoreTransitions edge rest) = case unloadLabel ne actor (transitionAction edge) of
  Yes here => Left (ActionOccursHere edge rest here)
  No different => case locateUnload ne actor rest of
    Left later => Left (ActionOccursLater edge rest later)
    Right safe => Right (NoParentUnloadStep edge rest different safe)

0 installedThrough : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {before, last : SystemState name key value world error} ->
  {tape : Transitions before last} -> InstalledTrace name key world error value ne ke actor tape -> installedAt @{ne} actor last = True
installedThrough (InstalledEnd live) = live
installedThrough (InstalledStep _ _ _ _ _ rest) = installedThrough rest

0 activeAtQuietEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (last : SystemState name key value world error) -> (actor : name) ->
  quiet @{ne} @{ke} last = True -> installedAt @{ne} actor last = True -> supportedActiveAt @{ne} actor last = True
activeAtQuietEnd ne ke last actor settled live = inspect (supportedActiveAt @{ne} actor last) Refl
  where
    0 inspect : (value : Bool) -> supportedActiveAt @{ne} actor last = value -> supportedActiveAt @{ne} actor last = True
    inspect True yes = yes
    inspect False no = void (uninhabited (trans (sym (quietInactive ne ke last settled actor no)) live))

0 memberGenerationName : {name : Type} -> {stamp : RegistrationGeneration name} -> {stamps : List (RegistrationGeneration name)} ->
  Elem stamp stamps -> Elem (generationName stamp) (map generationName stamps)
memberGenerationName Here = Here
memberGenerationName (There member) = There (memberGenerationName member)

0 birthParentLive : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : ReachedPruneData ne ke protocol whole) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan ne whole index events ->
  {child, parent : name} -> {component : Component key value world error} ->
  (occ : LocatedActionOccurrence (OInsert child (ChildOf parent) component) whole) ->
  ExactBirthScope ne (closingNames index) (MoreTransitions (locatedTransition occ) (afterActionOccurrence occ)) (OInsert child (ChildOf parent) component)
birthParentLive {name} {key} {world} {error} {value} {ne} {ke} {protocol} {last} {whole} physical {index} scan
    {child} {parent} {component} occ survives = case locateUnload ne parent (afterActionOccurrence occ) of
  Left closed => void (survives (memberGenerationName {stamp = registrationGeneration birth}
    (classInScanner scan (registrationGeneration birth) (MkDeletedGenerationClassification parent component birth Refl closed))))
  Right safe =>
    let 0 installed = o19InstalledNoUnloadTrace ne ke parent suffix
          (snd (alignedAppendSplit (beforeActionOccurrence occ) suffix
            (replace {p = AlignedTransitions name key world error value ne ke} (sym (actionOccurrenceDecomposition occ)) (pruneAligned physical))))
          (NoParentUnloadStep (locatedTransition occ) (afterActionOccurrence occ) (\eq => disjoint (trans (sym (locatedAction occ)) eq)) safe)
          (o20ParentInstalledAtRegistrationCut name key world error value protocol ne (beforeActionOccurrence occ) (locatedTransition occ)
            (afterActionOccurrence occ) child parent component (locatedAction occ)
            (replace {p = RegistrationDiscipline protocol ne} (sym (actionOccurrenceDecomposition occ)) (pruneDiscipline physical))) in
      exactMaskFromInstallation installed (activeAtQuietEnd ne ke last parent (pruneQuiet physical) (installedThrough installed))
  where
    0 birth : LocatedGeneratedRegistration child parent component whole
    birth = MkLocatedGeneratedRegistration (actionBeforeState occ) (actionAfterState occ) (beforeActionOccurrence occ)
      (locatedTransition occ) (afterActionOccurrence occ) (locatedAction occ) (actionOccurrenceDecomposition occ)

    0 suffix : Transitions (actionBeforeState occ) last
    suffix = MoreTransitions (locatedTransition occ) (afterActionOccurrence occ)

    0 disjoint : Not (the (Action name key value world error) (OInsert child (ChildOf parent) component) = LUnload parent)
    disjoint Refl impossible

0 requiredScope : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : ReachedPruneData ne ke protocol whole) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} -> ReachedPruneScan ne whole index events ->
  (action : Action name key value world error) -> (occ : LocatedActionOccurrence action whole) ->
  ExactBirthScope ne (closingNames index) (MoreTransitions (locatedTransition occ) (afterActionOccurrence occ)) action
requiredScope physical scan (OInsert _ (ChildOf _) _) occ = birthParentLive physical scan occ
requiredScope _ _ (OInsert _ Root _) _ = ()
requiredScope _ _ (ORetire _) _ = ()
requiredScope _ _ (ORemove _) _ = ()
requiredScope _ _ (LBegin _) _ = ()
requiredScope _ _ (LAdvance _) _ = ()
requiredScope _ _ (LLeave _) _ = ()
requiredScope _ _ (LDivert _) _ = ()
requiredScope _ _ (LUnload _) _ = ()

||| The scope is that of the actual accepted generated scan, not a given
||| set of names assumed to produce a successful native seed.
export
0 exactScannedSeedStructure : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : ReachedPruneData ne ke protocol whole) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} -> ReachedPruneScan ne whole index events ->
  ExactSeedStructure ne ke protocol whole (closingNames index)
exactScannedSeedStructure {name} {key} {world} {error} {value} {ne} {ke} {last} physical {index} scan =
  MkExactSeedStructure (pruneAligned physical) (pruneDiscipline physical) (pruneValid0 physical)
    (pruneEmpty0 physical) (pruneTotal physical) (pruneQuiet physical) kept (\occ => requiredScope physical scan _ occ)
  where
    0 kept : (actor : name) -> supportedActiveAt @{ne} actor last = True -> Not (Elem actor (closingNames index))
    kept actor active member = case endpointNamesWithdrawn (reachedPruningEndpoint physical scan (reachedClosingPruning physical scan)) actor member of
      NameAlreadyAbsent missing _ => void (uninhabited (trans (sym (rewrite missing in Refl)) active))
      VestigialNameWithdrawn cell found _ inactive _ _ => reject cell found inactive
      where
        0 reject : (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry last) = Just cell ->
          installed (fiberLifecycle cell) = False -> Void
        reject (MkFiber _ _ _ _ (Active _ _)) _ Refl impossible
        reject (MkFiber _ _ _ _ (Reloading _ _ _)) _ Refl impossible
        reject (MkFiber _ _ _ _ (Unloading _ _ _)) _ Refl impossible
        reject (MkFiber _ _ _ _ (Inactive _)) found _ = uninhabited (trans (sym (rewrite found in Refl)) active)

||| The authentic source assumptions needed for pruning, with inactive
||| rows recovered by exact Def.19 rather than a silent source premise.
export
0 exactSourcePruningData : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> ExactPhysicalObservation model ->
  (uniform : ExactUniformNative ne ke whole stage effect) ->
  AlignedTransitions name key world error value ne ke whole -> RegistrationDiscipline protocol ne whole ->
  registryWellFormed @{ne} @{ke} first = True -> bindings (registry first) = [] ->
  quiet @{ne} @{ke} last = True -> noFailedFibers last = True -> TraceComponentsTotal ne ke whole ->
  UniqueRawNameInsertions name key world error value ne ke whole -> ReachedPruneData ne ke protocol whole
exactSourcePruningData {ne} {ke} {whole} model obs uniform aligned discipline valid empty settled healthy provisions fresh =
  case exactOriginalInventory ne ke whole empty aligned model obs (nativeLaws uniform) of
    (_ ** (inventory, actual)) => MkReachedPruneData aligned discipline valid empty settled healthy provisions fresh
      (exactUninstalledRow model obs (nativeLaws uniform) empty actual inventory)

||| Native closing-free seed plus source projection, already referencing
||| the exact scanner scope used by reached Lemma-57 pruning.
public export
record ExactScannedSeed {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {protocol : RegistrationProtocol key value world error}
  {first, last : SystemState name key value world error} {whole : Transitions first last}
  {stage : name -> Type} {effect : (actor : name) -> stage actor -> EffFn gamma}
  (model : ExactPhysicalRealization ne ke whole stage effect) (index : RegistrationIndexState name) where
  constructor MkExactScannedSeed
  generatedSeed : ExactSourceSeed {protocol} model (closingNames index)
  0 generatedSeedHealthy : noFailedFibers (seedCut (exactProjectedSeed generatedSeed)) = True
  0 generatedSeedQuiet : quiet @{ne} @{ke} (seedCut (exactProjectedSeed generatedSeed)) = True
  0 generatedSeedEndpoint : CanonicalEndpointRelation name key world error value ne ke last (seedCut (exactProjectedSeed generatedSeed))
  0 generatedSeedScope : endpointWithdrawnNames generatedSeedEndpoint = closingNames index

||| Produce the native source-to-seed obligation of Theorem 73(1).
||| Authentic forest membership is used only for the physical deletion
||| classification; all the projected guards and effects are proved on
||| the actual seed constructed by the R61 plan fold.
export
0 constructScannedUniformSeed : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> ExactPhysicalObservation model ->
  (uniform : ExactUniformNative ne ke whole stage effect) -> ExactSeedCoordinates model uniform ->
  ((label : L3R61Forward whole) -> TotalNativeStep (forwardStep label)) ->
  ReachedPruneData ne ke protocol whole ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} -> ReachedPruneScan ne whole index events ->
  ExactScannedSeed {protocol} model index
constructScannedUniformSeed {name} {key} {world} {error} {value} {ne} {ke} {protocol} {last} {whole} model obs uniform coordinates ready physical {index} scan =
  finish (constructExactSourceSeed model obs (nativeLaws uniform) (uniformSeedModel model uniform coordinates (pruneEmpty0 physical) ready) structure)
  where
    0 structure : ExactSeedStructure ne ke protocol whole (closingNames index)
    structure = exactScannedSeedStructure physical scan

    0 finish : (result : ExactSourceSeed {protocol} model (closingNames index)) -> ExactScannedSeed {protocol} model index
    finish result = case exactProjectedQuietHealthy ne ke (alignedTraceWellFormedEnd ne ke whole (pruneAligned physical) (pruneValid0 physical))
        (alignedTraceWellFormedEnd ne ke (seedTracePrefix (exactProjectedSeed result)) (wordAligned (seedPrefixWord (exactProjectedSeed result))) (pruneValid0 physical))
        (pruneQuiet physical) (pruneHealthy physical) (seedCutShape (exactProjectedSeed result)) (seedKeptActive structure) (sourceToSeedEffects result) of
      (settled, good) => case exactSeedEndpointRelation ne ke (reachedPruningEndpoint physical scan (reachedClosingPruning physical scan))
          (pruneQuiet physical) (pruneHealthy physical) (seedCutShape (exactProjectedSeed result)) (sourceToSeedEffects result)
          (uniformSeedActiveUndo model uniform coordinates obs (pruneEmpty0 physical) (pruneAligned physical) (exactProjectedSeed result)) of
        (endpoint ** scope) => MkExactScannedSeed result good settled endpoint scope
