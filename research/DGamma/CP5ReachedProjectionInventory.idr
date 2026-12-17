module DGamma.CP5ReachedProjectionInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5O20ChainCurrentDisappearanceSpike
import DGamma.CP5O20DiscardedBirthOriginSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5O20RetainedClosingIndexSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProjectionHead
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5ReachedPruning
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

0 namedDeletedStamp : {name : Type} -> {actor : name} -> (stamps : List (RegistrationGeneration name)) ->
  Elem actor (map generationName stamps) -> (stamp : RegistrationGeneration name ** (generationName stamp = actor, Elem stamp stamps))
namedDeletedStamp (stamp :: rest) Here = (stamp ** (Refl, Here))
namedDeletedStamp (_ :: rest) (There later) = case namedDeletedStamp rest later of
  (stamp ** (named, member)) => (stamp ** (named, There member))

||| A nominal withdrawal identifies its authentic classified occurrence on
||| the original tape. Under raw freshness every actor has just one birth.
export
0 reachedNamedClosure :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan ne original index events -> (actor : name) -> Elem actor (closingNames index) ->
  (site : Nat ** DeletedGenerationClassification name key world error value ne original (MkRegistrationGeneration actor site))
reachedNamedClosure {name} {key} {world} {error} {value} {ne} {original} {index} {events} scan actor omitted =
  case namedDeletedStamp (indexedDeletedGenerations index) omitted of
    (MkRegistrationGeneration _ site ** (Refl, found)) => (site ** o20DiscardedOriginClassified name key world error value ne original _
      (o20NativeDiscardedOrigin name key world error value ne Z emptyRegistrationIndex original index events (reachedBirthScan scan) _ found))

export
0 rootBirthNotWithdrawn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan ne original index events -> UniqueRawNameInsertions name key world error value ne ke original ->
  (actor : name) -> (component : Component key value world error) -> LocatedActionOccurrence (OInsert actor Root component) original ->
  Not (Elem actor (closingNames index))
rootBirthNotWithdrawn {name} {key} {world} {error} {value} {ne} {ke} {original} scan fresh actor component birth omitted =
  case reachedNamedClosure scan actor omitted of
    (_ ** classified) => case l3r1ClassifiedInsertOccurrence classified of
      (other ** _) => noRootChild (cong fst (uniqueRawBirthMetadata name key world error value ne ke original fresh actor Root
        (ChildOf (deletedParent classified)) component (deletedComponent classified) birth other))
  where
    0 noRootChild : {parent : name} -> Root = ChildOf parent -> Void
    noRootChild Refl impossible

0 noUnloadOpposes :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {before, final : SystemState name key value world error} -> {suffix : Transitions before final} ->
  NoParentUnload actor suffix -> ActionOccurs (LUnload actor) suffix -> Void
noUnloadOpposes (NoParentUnloadStep _ _ excludes _) (ActionOccursHere _ _ label) = excludes label
noUnloadOpposes (NoParentUnloadStep _ _ _ later) (ActionOccursLater _ _ occurrence) = noUnloadOpposes later occurrence

||| Every retained generated registration must survive projection. If the
||| same raw name were withdrawn, freshness would identify both births and
||| place the certified parent Unload strictly inside this no-Unload suffix.
export
0 retainedBirthNotWithdrawn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final, before, afterState : SystemState name key value world error} ->
  {original : Transitions initial final} -> {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan ne original index events -> UniqueRawNameInsertions name key world error value ne ke original ->
  (prior : Transitions initial before) -> (birth : Transition before afterState) -> (later : Transitions afterState final) ->
  appendTransitions prior (MoreTransitions birth later) = original ->
  (child, parent : name) -> (component : Component key value world error) ->
  transitionAction birth = OInsert child (ChildOf parent) component -> NoParentUnload parent later ->
  Not (Elem child (closingNames index))
retainedBirthNotWithdrawn {name} {key} {world} {error} {value} {ne} {ke} {before} {afterState} {original} scan fresh
    prior birth later split child parent component shape noUnload omitted =
  case reachedNamedClosure scan child omitted of
    (site ** classified) => case l3r1ClassifiedInsertOccurrence classified of
      (other ** atStamp) => checkClosing site classified other atStamp
  where
    0 here : LocatedActionOccurrence (OInsert child (ChildOf parent) component) original
    here = MkLocatedActionOccurrence before afterState prior birth later shape split

    0 sameParent : {a, b : name} -> ChildOf a = ChildOf b -> a = b
    sameParent Refl = Refl

    0 checkClosing : (site : Nat) ->
      (classified : DeletedGenerationClassification name key world error value ne original (MkRegistrationGeneration child site)) ->
      (other : LocatedActionOccurrence (OInsert child (ChildOf (deletedParent classified)) (deletedComponent classified)) original) ->
      locatedRegistrationGeneration other = MkRegistrationGeneration child site -> Void
    checkClosing site classified other atStamp =
      case o20DeletedBirthClosingIndex name key world error value ne original _ classified of
        (unload ** (greater, observed)) => noUnloadOpposes noUnload
          (o20UnloadBeyondBirthCut name key world error value prior birth later unload parent
            (replace {p = \n => LT n unload} position greater)
            (trans (cong (rawClosingActionAt name key world error value unload) split)
              (trans observed (cong (Just . LUnload) parentSame))))
      where
        0 position : registrationOrdinal (deletedOccurrence classified) = transitionCount prior
        position = trans (cong generationBirthOrdinal (deletedOccurrenceGeneration classified))
          (trans (sym (cong generationBirthOrdinal atStamp))
            (uniqueInsertionPosition fresh child (ChildOf (deletedParent classified)) (ChildOf parent) (deletedComponent classified) component other here))

        0 parentSame : deletedParent classified = parent
        parentSame = sameParent (cong fst (uniqueRawBirthMetadata name key world error value ne ke original fresh child
          (ChildOf (deletedParent classified)) (ChildOf parent) (deletedComponent classified) component other here))

0 keptRootAtOriginalCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final, before, afterState : SystemState name key value world error} -> {original : Transitions initial final} ->
  (physical : ReachedTapeData ne ke protocol original) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} -> ReachedPruneScan ne original index events ->
  (prior : Transitions initial before) -> (step : Transition before afterState) -> (later : Transitions afterState final) ->
  appendTransitions prior (MoreTransitions step later) = original -> RootOrchestrationStep ne step ->
  KeepsNativeHead ne ke (closingNames index) later (transitionAction step)
keptRootAtOriginalCut {name} {key} {world} {error} {value} {ne} {ke} {before} {afterState} {original} physical {index} scan prior step later split root =
  readRoot root
  where
    0 fromLookup : (actor : name) -> (row : Fiber name key value world error) -> lookupFiber @{ne} actor (registry before) = Just row ->
      fiberParent row = Root -> LocatedActionOccurrence (OInsert actor Root (fiberComponent row)) original
    fromLookup actor row found parentExact = replace {p = \p => LocatedActionOccurrence (OInsert actor p (fiberComponent row)) original} parentExact
      (rawMetadataBirthAtPrefix name key world error value ne ke original prior (MoreTransitions step later) split
        (fst (alignedAppendSplit prior (MoreTransitions step later)
          (replace {p = AlignedTransitions name key world error value ne ke} (sym split) (reachedAligned physical))))
        (reachedEmpty0 physical) actor row found)

    0 readRoot : RootOrchestrationStep ne step -> KeepsNativeHead ne ke (closingNames index) later (transitionAction step)
    readRoot (RootInsertStep {n} {component} label) = replace {p = KeepsNativeHead ne ke (closingNames index) later} (sym label)
      (rootBirthNotWithdrawn scan (reachedFresh physical) n component
        (MkLocatedActionOccurrence before afterState prior step later label split))
    readRoot (RootRetireStep {n} row found parentExact label) = replace {p = KeepsNativeHead ne ke (closingNames index) later} (sym label)
      (rootBirthNotWithdrawn scan (reachedFresh physical) n (fiberComponent row) (fromLookup n row found parentExact))
    readRoot (RootRemoveStep {n} row found parentExact label) = replace {p = KeepsNativeHead ne ke (closingNames index) later} (sym label)
      (rootBirthNotWithdrawn scan (reachedFresh physical) n (fiberComponent row) (fromLookup n row found parentExact))

||| Root channels retain exactly the literal orchestration input word.
||| Proof follows the scan: on an omitted root action, the real source
||| owner has a root birth, contradicting classified generated withdrawal.
export
0 reachedRetainedRootWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  (physical : ReachedTapeData ne ke protocol original) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} -> ReachedPruneScan ne original index events ->
  {slots : List (GuardSlot name key world error value)} ->
  ReachedRetainedWord ne ke (closingNames index) Z original slots ->
  selectFlagged (map (chainRole RootChain . slotRole) slots) (map slotAction slots) = rootProjection ne original
reachedRetainedRootWord {name} {key} {world} {error} {value} {ne} {ke} {final} {initial} {original} physical {index} scan = walk NoTransitions Refl
  where
    0 readSlots : List (GuardSlot name key world error value) -> List (Action name key value world error)
    readSlots rows = selectFlagged (map (chainRole RootChain . slotRole) rows) (map slotAction rows)

    0 walk : {before : SystemState name key value world error} -> (prior : Transitions initial before) ->
      {suffix : Transitions before final} -> appendTransitions prior suffix = original ->
      {site : Nat} -> {slots : List (GuardSlot name key world error value)} ->
      ReachedRetainedWord ne ke (closingNames index) site suffix slots -> readSlots slots = rootProjection ne suffix
    walk prior split RetainedEnd = Refl
    walk {before} {slots} prior split (RetainedSkip {step} {rest} omitted tail) =
      skipRoot (rootCommand ne before (transitionAction step)) Refl
      where
        0 skipRoot : (flag : Bool) -> rootCommand ne before (transitionAction step) = flag ->
          readSlots slots = rootProjection ne (MoreTransitions step rest)
        skipRoot False read = rewrite read in walk (appendTransitions prior (MoreTransitions step NoTransitions))
          (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) tail
        skipRoot True read = void (omitted (keptRootAtOriginalCut physical scan prior step rest split (rootStepFromFlag ne step read)))
    walk {before} prior split (RetainedTake {site} {step} {rest} {slots = tailSlots} retained tail) =
      takeRoot (rootCommand ne before (transitionAction step)) Refl
      where
        0 takeRoot : (flag : Bool) -> rootCommand ne before (transitionAction step) = flag ->
          readSlots (reachedSlot ne site before (transitionAction step) :: tailSlots) = rootProjection ne (MoreTransitions step rest)
        takeRoot False read = rewrite trans (reachedSlotRootFlag ne site before (transitionAction step)) read in rewrite read in
          walk (appendTransitions prior (MoreTransitions step NoTransitions))
            (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) tail
        takeRoot True read = rewrite trans (reachedSlotRootFlag ne site before (transitionAction step)) read in rewrite read in
          cong (transitionAction step ::) (walk (appendTransitions prior (MoreTransitions step NoTransitions))
            (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) tail)

export
0 reachedReplayRoots :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  (physical : ReachedTapeData ne ke protocol original) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} -> ReachedPruneScan ne original index events ->
  (seed : ReachedProjectionTape ne ke protocol (closingNames index) Z original initial) ->
  rootProjection ne (projectedTape seed) = rootProjection ne original
reachedReplayRoots physical scan seed = trans (rootWordByFlags (projectedWord seed))
  (trans (cong (\flags => selectFlagged flags (map slotAction (projectedSlots seed))) (projectedRootFlags seed))
    (reachedRetainedRootWord physical scan (retainedOccurrences seed)))

public export
0 projectedChildBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  List (GuardSlot name key world error value) -> List (Action name key value world error)
projectedChildBirths slots = map slotAction (filter (isGeneratedRegistrationAction . slotAction) slots)

public export
0 eventBirthAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationEvent name key world error value -> Action name key value world error
eventBirthAction event = OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event)

||| Complete retained-child birth inventory, in the actual projected word.
||| No endpoint-only census is used (removed children occur here too).
export
0 reachedRetainedChildWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : ReachedPruneScan ne original index events) -> UniqueRawNameInsertions name key world error value ne ke original ->
  {slots : List (GuardSlot name key world error value)} -> ReachedRetainedWord ne ke (closingNames index) Z original slots ->
  projectedChildBirths slots = map eventBirthAction events
reachedRetainedChildWord {name} {key} {world} {error} {value} {ne} {ke} {initial} {final} {original} {index} scan unique kept =
  walk NoTransitions Refl kept (reachedBirthScan scan)
  where
    0 namesIn : {stamp : RegistrationGeneration name} -> {stamps : List (RegistrationGeneration name)} ->
      Elem stamp stamps -> Elem (generationName stamp) (map generationName stamps)
    namesIn Here = Here
    namesIn (There later) = There (namesIn later)

    0 dropped : {before, afterState : SystemState name key value world error} ->
      (prior : Transitions initial before) -> (birth : Transition before afterState) -> (later : Transitions afterState final) ->
      appendTransitions prior (MoreTransitions birth later) = original ->
      (child, parent : name) -> (component : Component key value world error) ->
      transitionAction birth = OInsert child (ChildOf parent) component -> ActionOccurs (LUnload parent) later -> Elem child (closingNames index)
    dropped prior birth later split child parent component shape unload =
      classify (MkLocatedGeneratedRegistration before afterState prior birth later shape split) unload
      where
        0 classify : (occurrence : LocatedGeneratedRegistration child parent component original) ->
          ActionOccurs (LUnload parent) (afterRegistration occurrence) -> Elem child (closingNames index)
        classify occurrence closes = namesIn {stamp = registrationGeneration occurrence}
          (classInScanner scan _ (MkDeletedGenerationClassification parent component occurrence Refl closes))

    0 walk : {before : SystemState name key value world error} -> (prior : Transitions initial before) ->
      {suffix : Transitions before final} -> appendTransitions prior suffix = original ->
      {site : Nat} -> {atCut : RegistrationIndexState name} -> {rows : List (RegistrationEvent name key world error value)} ->
      {slots : List (GuardSlot name key world error value)} -> ReachedRetainedWord ne ke (closingNames index) site suffix slots ->
      O20NativeActivationScan ne site atCut suffix index rows -> projectedChildBirths slots = map eventBirthAction rows
    walk prior split RetainedEnd O20ActivationScanEnd = Refl
    walk prior split (RetainedSkip _ proofTail) (O20ActivationScanOrdinary action step rest shape ordinary next) =
      walk (appendTransitions prior (MoreTransitions step NoTransitions))
        (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) proofTail next
    walk prior split (RetainedTake _ proofTail) (O20ActivationScanOrdinary action step rest shape ordinary next) =
      rewrite trans (cong isGeneratedRegistrationAction shape) ordinary in
      walk (appendTransitions prior (MoreTransitions step NoTransitions))
        (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) proofTail next
    walk prior split (RetainedSkip _ proofTail) (O20ActivationScanDeleted step rest shape discarded next) =
      walk (appendTransitions prior (MoreTransitions step NoTransitions))
        (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) proofTail next
    walk prior split {atCut = MkRegistrationIndexState _ _ _ _} (RetainedTake keep proofTail)
        (O20ActivationScanDeleted {child} {parent} {component} step rest shape discarded next) =
      void (replace {p = KeepsNativeHead ne ke (closingNames index) rest} shape keep
        (dropped prior step rest split child parent component shape (deletedParentEpisodeCloses discarded)))
    walk prior split {atCut = MkRegistrationIndexState _ _ _ _} (RetainedSkip skip proofTail)
        (O20ActivationScanRetained {child} {parent} {component} step rest shape retained next) =
      void (skip (replace {p = KeepsNativeHead ne ke (closingNames index) rest} (sym shape)
        (retainedBirthNotWithdrawn scan unique prior step rest split child parent component shape (survivingParentEpisodeOpen retained))))
    walk prior split {atCut = MkRegistrationIndexState _ _ _ _} (RetainedTake keep proofTail)
        (O20ActivationScanRetained {child} {parent} {component} step rest shape retained next) =
      rewrite shape in cong (OInsert child (ChildOf parent) component ::)
        (walk (appendTransitions prior (MoreTransitions step NoTransitions))
          (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) proofTail next)

public export
0 nativeGeneratedControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> SystemState name key value world error -> Action name key value world error -> Bool
nativeGeneratedControl ne state action@(ORetire _) = not (rootCommand ne state action)
nativeGeneratedControl ne state action@(ORemove _) = not (rootCommand ne state action)
nativeGeneratedControl _ _ _ = False

0 generatedControlFlag :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (site : Nat) -> (state : SystemState name key value world error) -> (action : Action name key value world error) ->
  chainRole A9Chain (slotRole (reachedSlot ne site state action)) = nativeGeneratedControl ne state action
generatedControlFlag ne site state (OInsert _ Root _) = Refl
generatedControlFlag ne site state (OInsert _ (ChildOf _) _) = Refl
generatedControlFlag ne site state (ORetire n) with (rootCommand ne state (ORetire n))
  generatedControlFlag ne site state (ORetire n) | True = Refl
  generatedControlFlag ne site state (ORetire n) | False = Refl
generatedControlFlag ne site state (ORemove n) with (rootCommand ne state (ORemove n))
  generatedControlFlag ne site state (ORemove n) | True = Refl
  generatedControlFlag ne site state (ORemove n) | False = Refl
generatedControlFlag ne site state (LBegin _) = Refl
generatedControlFlag ne site state (LAdvance _) = Refl
generatedControlFlag ne site state (LLeave _) = Refl
generatedControlFlag ne site state (LDivert _) = Refl
generatedControlFlag ne site state (LUnload _) = Refl

0 controlRetainedExactlyWhenOwnerRetained :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (withdrawn : List name) ->
  {before, middle, final : SystemState name key value world error} -> (tail : Transitions middle final) ->
  (action : Action name key value world error) -> nativeGeneratedControl ne before action = True ->
  (KeepsNativeHead ne ke withdrawn tail action -> Not (Elem (actionOwner action) withdrawn),
   Not (Elem (actionOwner action) withdrawn) -> KeepsNativeHead ne ke withdrawn tail action)
controlRetainedExactlyWhenOwnerRetained ne ke withdrawn tail (OInsert _ _ _) Refl impossible
controlRetainedExactlyWhenOwnerRetained ne ke withdrawn tail (ORetire _) _ = (id, id)
controlRetainedExactlyWhenOwnerRetained ne ke withdrawn tail (ORemove _) _ = (id, id)
controlRetainedExactlyWhenOwnerRetained ne ke withdrawn tail (LBegin _) Refl impossible
controlRetainedExactlyWhenOwnerRetained ne ke withdrawn tail (LAdvance _) Refl impossible
controlRetainedExactlyWhenOwnerRetained ne ke withdrawn tail (LLeave _) Refl impossible
controlRetainedExactlyWhenOwnerRetained ne ke withdrawn tail (LDivert _) Refl impossible
controlRetainedExactlyWhenOwnerRetained ne ke withdrawn tail (LUnload _) Refl impossible

0 retainedControlCons : {a, b : Type} -> Bool -> Dec b -> a -> List a -> List a
retainedControlCons False _ _ tail = tail
retainedControlCons True (Yes _) _ tail = tail
retainedControlCons True (No _) action tail = action :: tail

public export
0 retainedGeneratedControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (withdrawn : List name) -> {before, final : SystemState name key value world error} ->
  Transitions before final -> List (Action name key value world error)
retainedGeneratedControls ne withdrawn NoTransitions = []
retainedGeneratedControls ne withdrawn (MoreTransitions {first} step rest) =
  retainedControlCons (nativeGeneratedControl ne first (transitionAction step))
    (isElem @{ne} (actionOwner (transitionAction step)) withdrawn) (transitionAction step) (retainedGeneratedControls ne withdrawn rest)

||| All and only generated retire/remove occurrences of retained names.
||| This keeps multiplicity and authentic source cuts, not an ordering
||| assumption relating the two originals' generated-control chains.
export
0 reachedRetainedControlWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (withdrawn : List name) ->
  {before, final : SystemState name key value world error} -> {suffix : Transitions before final} ->
  {site : Nat} -> {slots : List (GuardSlot name key world error value)} -> ReachedRetainedWord ne ke withdrawn site suffix slots ->
  selectFlagged (map (chainRole A9Chain . slotRole) slots) (map slotAction slots) = retainedGeneratedControls ne withdrawn suffix
reachedRetainedControlWord ne ke withdrawn RetainedEnd = Refl
reachedRetainedControlWord {name} {key} {world} {error} {value} ne ke withdrawn {before} {slots} (RetainedSkip {step} {rest} omitted tail) =
  observe (nativeGeneratedControl ne before (transitionAction step)) Refl
  where
    0 observe : (flag : Bool) -> nativeGeneratedControl ne before (transitionAction step) = flag ->
      selectFlagged (map (chainRole A9Chain . slotRole) slots) (map slotAction slots) = retainedGeneratedControls ne withdrawn (MoreTransitions step rest)
    observe False checked = rewrite checked in reachedRetainedControlWord ne ke withdrawn tail
    observe True checked = rewrite checked in test (isElem @{ne} (actionOwner (transitionAction step)) withdrawn) Refl
      where
        0 test : (seen : Dec (Elem (actionOwner (transitionAction step)) withdrawn)) ->
          isElem @{ne} (actionOwner (transitionAction step)) withdrawn = seen ->
          selectFlagged (map (chainRole A9Chain . slotRole) slots) (map slotAction slots) =
          retainedControlCons True (isElem @{ne} (actionOwner (transitionAction step)) withdrawn) (transitionAction step) (retainedGeneratedControls ne withdrawn rest)
        test (Yes _) agrees = rewrite agrees in reachedRetainedControlWord ne ke withdrawn tail
        test (No outside) _ = void (omitted (snd (controlRetainedExactlyWhenOwnerRetained ne ke withdrawn {before} rest (transitionAction step) checked) outside))
reachedRetainedControlWord {name} {key} {world} {error} {value} ne ke withdrawn {before} {site} (RetainedTake {step} {rest} {slots} kept tail) =
  observe (nativeGeneratedControl ne before (transitionAction step)) Refl
  where
    0 observe : (flag : Bool) -> nativeGeneratedControl ne before (transitionAction step) = flag ->
      selectFlagged (map (chainRole A9Chain . slotRole) (reachedSlot ne site before (transitionAction step) :: slots))
        (map slotAction (reachedSlot ne site before (transitionAction step) :: slots)) = retainedGeneratedControls ne withdrawn (MoreTransitions step rest)
    observe False checked = rewrite trans (generatedControlFlag ne site before (transitionAction step)) checked in rewrite checked in
      reachedRetainedControlWord ne ke withdrawn tail
    observe True checked = rewrite trans (generatedControlFlag ne site before (transitionAction step)) checked in rewrite checked in
      test (isElem @{ne} (actionOwner (transitionAction step)) withdrawn) Refl
      where
        0 test : (seen : Dec (Elem (actionOwner (transitionAction step)) withdrawn)) ->
          isElem @{ne} (actionOwner (transitionAction step)) withdrawn = seen ->
          transitionAction step :: selectFlagged (map (chainRole A9Chain . slotRole) slots) (map slotAction slots) =
          retainedControlCons True (isElem @{ne} (actionOwner (transitionAction step)) withdrawn) (transitionAction step) (retainedGeneratedControls ne withdrawn rest)
        test (Yes omitted) _ = void (fst (controlRetainedExactlyWhenOwnerRetained ne ke withdrawn {before} rest (transitionAction step) checked) kept omitted)
        test (No _) agrees = rewrite agrees in cong (transitionAction step ::) (reachedRetainedControlWord ne ke withdrawn tail)
