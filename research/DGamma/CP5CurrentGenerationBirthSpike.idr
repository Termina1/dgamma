module DGamma.CP5CurrentGenerationBirthSpike

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4DeletionBoundaryPlan
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP4DeletionGenerationUnique
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| An authenticated scanner stamp names an actual insertion of the selected
||| raw name in the ORIGINAL checked trace. No caller-selected origin map.
public export
record CurrentGenerationBirth
  (name, key, world, error : Type) (value : key -> Type)
  {initial, finalState : SystemState name key value world error}
  (trace : Transitions initial finalState) (selected : name)
  (generation : RegistrationGeneration name) where
  constructor MkCurrentGenerationBirth
  currentBirthParent : Parent name
  currentBirthComponent : Component key value world error
  currentLocatedBirth : LocatedActionOccurrence
    (OInsert selected currentBirthParent currentBirthComponent) trace
  0 currentBirthStampExact : generation =
    MkRegistrationGeneration selected (locatedActionOrdinal currentLocatedBirth)

||| Observe the exact dictionary decision once, retaining its equation.
0 currentPutObserved :
  (name : Type) -> (nameEq : DecEq name) ->
  (inserted : name) -> (fresh : RegistrationGeneration name) ->
  (candidate : name) -> (current : RegistrationGeneration name) ->
  (rest : GenerationEnvironment name) -> (observed : Dec (inserted = candidate)) ->
  (decEq @{nameEq} inserted candidate = observed) ->
  (putCurrentGeneration @{nameEq} inserted fresh ((candidate, current) :: rest) =
    (case observed of
      Yes same => (inserted, fresh) :: rest
      No distinct => (candidate, current) :: putCurrentGeneration @{nameEq} inserted fresh rest))
currentPutObserved name nameEq inserted fresh candidate current rest (Yes same) exact =
  rewrite exact in case same of Refl => Refl
currentPutObserved name nameEq inserted fresh candidate current rest (No distinct) exact =
  rewrite exact in Refl

||| A put entry is either the exact inserted pair or an actual old entry.
||| The recursive view is typed explicitly, never inferred through a local let.
0 currentPutEntryObserved :
  (name : Type) -> (nameEq : DecEq name) ->
  (inserted : name) -> (fresh : RegistrationGeneration name) ->
  (candidate : name) -> (current : RegistrationGeneration name) ->
  (rest : GenerationEnvironment name) -> (observed : Dec (inserted = candidate)) ->
  (decEq @{nameEq} inserted candidate = observed) ->
  ((selected : name) -> (generation : RegistrationGeneration name) ->
    Elem (selected, generation) (putCurrentGeneration @{nameEq} inserted fresh rest) ->
    Either ((selected, generation) = (inserted, fresh)) (Elem (selected, generation) rest)) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  Elem (selected, generation) (putCurrentGeneration @{nameEq} inserted fresh ((candidate, current) :: rest)) ->
  Either ((selected, generation) = (inserted, fresh)) (Elem (selected, generation) ((candidate, current) :: rest))
currentPutEntryObserved name nameEq inserted fresh candidate current rest (Yes same) exact recur selected generation member =
  case replace {p = Elem (selected, generation)}
    (currentPutObserved name nameEq inserted fresh candidate current rest (Yes same) exact) member of
    Here => Left Refl
    There later => Right (There later)
currentPutEntryObserved name nameEq inserted fresh candidate current rest (No distinct) exact recur selected generation member =
  case replace {p = Elem (selected, generation)}
    (currentPutObserved name nameEq inserted fresh candidate current rest (No distinct) exact) member of
    Here => Right Here
    There later => case recur selected generation later of
      Left same => Left same
      Right old => Right (There old)

0 currentPutEntryOrigin :
  (name : Type) -> (nameEq : DecEq name) ->
  (inserted : name) -> (fresh : RegistrationGeneration name) ->
  (live : GenerationEnvironment name) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  Elem (selected, generation) (putCurrentGeneration @{nameEq} inserted fresh live) ->
  Either ((selected, generation) = (inserted, fresh)) (Elem (selected, generation) live)
currentPutEntryOrigin name nameEq inserted fresh [] selected generation member = case member of
  Here => Left Refl
  There later => absurd later
currentPutEntryOrigin name nameEq inserted fresh ((candidate, current) :: rest) selected generation member =
  currentPutEntryObserved name nameEq inserted fresh candidate current rest
    (decEq @{nameEq} inserted candidate) Refl
    (currentPutEntryOrigin name nameEq inserted fresh rest) selected generation member

0 currentBirthAfterPut :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) -> (live : GenerationEnvironment name) ->
  (inserted : name) -> (fresh : RegistrationGeneration name) ->
  CurrentGenerationBirth name key world error value global inserted fresh ->
  ((selected : name) -> (generation : RegistrationGeneration name) ->
    Elem (selected, generation) live -> CurrentGenerationBirth name key world error value global selected generation) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  Elem (selected, generation) (putCurrentGeneration @{nameEq} inserted fresh live) ->
  CurrentGenerationBirth name key world error value global selected generation
currentBirthAfterPut name key world error value nameEq global live inserted fresh birth previous selected generation member =
  case currentPutEntryOrigin name nameEq inserted fresh live selected generation member of
    Left exact => case exact of Refl => birth
    Right old => previous selected generation old

||| The generation update introduces only the actual head insertion at its
||| authenticated global ordinal; all other entries retain their real births.
0 currentBirthAfterAction :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) -> (ordinal : Nat) ->
  (live : GenerationEnvironment name) -> (action : Action name key value world error) ->
  (occurrence : LocatedActionOccurrence action global) ->
  (locatedActionOrdinal occurrence = ordinal) ->
  ((selected : name) -> (generation : RegistrationGeneration name) ->
    Elem (selected, generation) live -> CurrentGenerationBirth name key world error value global selected generation) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  Elem (selected, generation) (advanceGenerationEnvironment @{nameEq} ordinal action live) ->
  CurrentGenerationBirth name key world error value global selected generation
currentBirthAfterAction name key world error value nameEq global ordinal live (OInsert inserted parent component) occurrence exact previous =
  currentBirthAfterPut name key world error value nameEq global live inserted (MkRegistrationGeneration inserted ordinal)
    (MkCurrentGenerationBirth parent component occurrence (sym (cong (MkRegistrationGeneration inserted) exact))) previous
currentBirthAfterAction name key world error value nameEq global ordinal live (ORetire actor) occurrence exact previous = previous
currentBirthAfterAction name key world error value nameEq global ordinal live (ORemove actor) occurrence exact previous =
  \selected, generation, member => previous selected generation (entryAfterDeleteComesFromOld nameEq actor live selected generation member)
currentBirthAfterAction name key world error value nameEq global ordinal live (LBegin actor) occurrence exact previous = previous
currentBirthAfterAction name key world error value nameEq global ordinal live (LAdvance actor) occurrence exact previous = previous
currentBirthAfterAction name key world error value nameEq global ordinal live (LDivert actor) occurrence exact previous = previous
currentBirthAfterAction name key world error value nameEq global ordinal live (LLeave actor) occurrence exact previous = previous
currentBirthAfterAction name key world error value nameEq global ordinal live (LUnload actor) occurrence exact previous = previous

export
0 currentBirthPrependLocation :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (step : Transition first middle) -> (rest : Transitions middle finalState) ->
  (action : Action name key value world error) ->
  LocatedActionOccurrence action rest -> LocatedActionOccurrence action (MoreTransitions step rest)
currentBirthPrependLocation name key world error value step rest action
  (MkLocatedActionOccurrence before afterState prior located later exact decomposition) =
    MkLocatedActionOccurrence before afterState (MoreTransitions step prior) located later exact
      (cong (MoreTransitions step) decomposition)

export
0 currentBirthPrependOrdinal :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {first, middle, finalState : SystemState name key value world error} ->
  (step : Transition first middle) -> (rest : Transitions middle finalState) ->
  (action : Action name key value world error) -> (occurrence : LocatedActionOccurrence action rest) ->
  (locatedActionOrdinal (currentBirthPrependLocation name key world error value step rest action occurrence) = S (locatedActionOrdinal occurrence))
currentBirthPrependOrdinal name key world error value step rest action
  (MkLocatedActionOccurrence before afterState prior located later exact decomposition) = Refl

||| Authenticate all current entries by forward induction over the exact scan.
||| The embedding is structural prefix inclusion and carries its ordinal law.
0 currentBirthScanInvariant :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {initial, finalState, first, last : SystemState name key value world error} ->
  (global : Transitions initial finalState) -> (segment : Transitions first last) ->
  (ordinal : Nat) -> (live : GenerationEnvironment name) ->
  (finalOrdinal : Nat) -> (finalLive : GenerationEnvironment name) ->
  GenerationTraceScan nameEq ordinal live segment finalOrdinal finalLive ->
  (embedding : (action : Action name key value world error) -> LocatedActionOccurrence action segment -> LocatedActionOccurrence action global) ->
  ((action : Action name key value world error) -> (occurrence : LocatedActionOccurrence action segment) ->
    (locatedActionOrdinal (embedding action occurrence) = ordinal + locatedActionOrdinal occurrence)) ->
  ((selected : name) -> (generation : RegistrationGeneration name) ->
    Elem (selected, generation) live -> CurrentGenerationBirth name key world error value global selected generation) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  Elem (selected, generation) finalLive -> CurrentGenerationBirth name key world error value global selected generation
currentBirthScanInvariant name key world error value nameEq global segment ordinal live finalOrdinal finalLive scan embedding exact previous =
  case scan of
    GenerationTraceScanEnd => previous
    GenerationTraceScanStep step rest tail =>
      currentBirthScanInvariant name key world error value nameEq global rest (S ordinal)
        (advanceGenerationEnvironment @{nameEq} ordinal (transitionAction step) live) finalOrdinal finalLive tail
        (\action, occurrence => embedding action (currentBirthPrependLocation name key world error value step rest action occurrence))
        (\action, occurrence => trans (exact action (currentBirthPrependLocation name key world error value step rest action occurrence))
          (trans (cong (ordinal +) (currentBirthPrependOrdinal name key world error value step rest action occurrence))
            (sym (plusSuccRightSucc ordinal (locatedActionOrdinal occurrence)))))
        (currentBirthAfterAction name key world error value nameEq global ordinal live (transitionAction step)
          (embedding (transitionAction step) (MkLocatedActionOccurrence _ _ NoTransitions step rest Refl Refl))
          (trans (exact (transitionAction step) (MkLocatedActionOccurrence _ _ NoTransitions step rest Refl Refl))
            (plusZeroRightNeutral ordinal)) previous)

||| A scan from the actual empty initial environment supplies its OWN located
||| original birth and exact current stamp. No uniqueness or chosen birth input.
export
0 currentBirthFromGenerationScan :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (finalOrdinal : Nat) -> (finalLive : GenerationEnvironment name) ->
  GenerationTraceScan nameEq Z [] trace finalOrdinal finalLive ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected finalLive = Just generation) ->
  CurrentGenerationBirth name key world error value trace selected generation
currentBirthFromGenerationScan name key world error value nameEq trace finalOrdinal finalLive scan selected generation current =
  currentBirthScanInvariant name key world error value nameEq trace trace Z [] finalOrdinal finalLive scan
    (\action, occurrence => occurrence) (\action, occurrence => Refl)
    (\actor, birth, member => absurd member) selected generation
    (currentGenerationEntryFromLookup nameEq selected generation finalLive current)

||| Reconcile the authenticated scan birth with R175 B10's actual component
||| birth at a reached prefix. Uniqueness is used only AFTER both are located.
export
0 currentBirthAtPrefixComponent :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, middle, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) ->
  (prior : Transitions initial middle) -> (later : Transitions middle finalState) ->
  (appendTransitions prior later = global) ->
  AlignedTransitions name key world error value nameEq keyEq prior ->
  (bindings (registry initial) = []) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq global ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  CurrentGenerationBirth name key world error value global selected generation ->
  (observed : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry middle) = Just observed) ->
  (parent : Parent name **
    birth : LocatedActionOccurrence (OInsert selected parent (fiberComponent observed)) global **
    generation = MkRegistrationGeneration selected (locatedActionOrdinal birth))
currentBirthAtPrefixComponent name key world error value nameEq keyEq global prior later decomposition aligned empty unique
  selected generation authentication observed found =
    case authentication of
      MkCurrentGenerationBirth scanParent scanComponent scanBirth exact =>
        case rawComponentBirthAtPrefix name key world error value nameEq keyEq global prior later decomposition aligned empty selected observed found of
          (parent ** birth) => (parent ** birth ** trans exact
            (cong (MkRegistrationGeneration selected)
              (uniqueInsertionPosition unique selected scanParent parent scanComponent (fiberComponent observed) scanBirth birth)))

export
0 currentBirthTraceAppendEmpty :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (appendTransitions trace NoTransitions = trace)
currentBirthTraceAppendEmpty name key world error value NoTransitions = Refl
currentBirthTraceAppendEmpty name key world error value (MoreTransitions step rest) =
  cong (MoreTransitions step) (currentBirthTraceAppendEmpty name key world error value rest)

||| Explicit observed remove view, not an inferred local evaluator view.
0 currentRemoveViewAbsent :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (actor : name) -> (ambient : world) -> (source : Registry name key value world error) ->
  (tag : RuleTag) -> (afterState : SystemState name key value world error) ->
  RemoveSuccessView name key world error value nameEq actor ambient source tag afterState ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} actor (registry afterState) = Nothing)
currentRemoveViewAbsent name key world error value nameEq actor ambient source _ _
  (MkRemoveSuccessView oldFiber found guards noChild) =
    DGamma.CP4DeletionSelectedOwn.lookupDeleteSelf @{nameEq} actor source

0 currentOwnerSourceObserved :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (action : Action name key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  ((parent : Parent name) -> (component : Component key value world error) ->
    Not (action = OInsert (actionOwner action) parent component)) ->
  (observed : Maybe (Fiber name key value world error)) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} (actionOwner action) (registry before) = observed) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} (actionOwner action) (registry before) = Just fiber)
currentOwnerSourceObserved name key world error value nameEq keyEq action before afterState tag raw notBirth Nothing exact =
  case rawAbsentOwnerInsertion name key world error value nameEq keyEq action before afterState tag raw exact of
    (parent ** component ** inserted) => void (notBirth parent component inserted)
currentOwnerSourceObserved name key world error value nameEq keyEq action before afterState tag raw notBirth (Just fiber) exact =
  (fiber ** exact)

||| The successful owner's endpoint lookup remains in the generation domain.
0 currentDomainOwnerAction :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (ordinal : Nat) -> (live : GenerationEnvironment name) ->
  (action : Action name key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  ((selected : name) -> (fiber : Fiber name key value world error) ->
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry before) = Just fiber) ->
    (generation : RegistrationGeneration name ** lookupCurrentGeneration @{nameEq} selected live = Just generation)) ->
  (observed : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} (actionOwner action) (registry afterState) = Just observed) ->
  (generation : RegistrationGeneration name ** lookupCurrentGeneration @{nameEq} (actionOwner action)
    (advanceGenerationEnvironment @{nameEq} ordinal action live) = Just generation)
currentDomainOwnerAction name key world error value nameEq keyEq ordinal live (OInsert actor parent component) before afterState tag raw previous observed found =
  (MkRegistrationGeneration actor ordinal ** lookupPutCurrentSelf nameEq actor (MkRegistrationGeneration actor ordinal) live)
currentDomainOwnerAction name key world error value nameEq keyEq ordinal live (ORemove actor) (MkSystemState ambient source) afterState tag raw previous observed found =
  case trans (sym (currentRemoveViewAbsent name key world error value nameEq actor ambient source tag afterState
    (removeSuccessView nameEq keyEq actor ambient source tag afterState raw))) found of Refl impossible
currentDomainOwnerAction name key world error value nameEq keyEq ordinal live (ORetire actor) before afterState tag raw previous observed found =
  case currentOwnerSourceObserved name key world error value nameEq keyEq (ORetire actor) before afterState tag raw
    (\parent, component, same => case same of Refl impossible)
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before)) Refl of
    (fiber ** present) => previous actor fiber present
currentDomainOwnerAction name key world error value nameEq keyEq ordinal live (LBegin actor) before afterState tag raw previous observed found =
  case currentOwnerSourceObserved name key world error value nameEq keyEq (LBegin actor) before afterState tag raw
    (\parent, component, same => case same of Refl impossible)
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before)) Refl of
    (fiber ** present) => previous actor fiber present
currentDomainOwnerAction name key world error value nameEq keyEq ordinal live (LAdvance actor) before afterState tag raw previous observed found =
  case currentOwnerSourceObserved name key world error value nameEq keyEq (LAdvance actor) before afterState tag raw
    (\parent, component, same => case same of Refl impossible)
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before)) Refl of
    (fiber ** present) => previous actor fiber present
currentDomainOwnerAction name key world error value nameEq keyEq ordinal live (LDivert actor) before afterState tag raw previous observed found =
  case currentOwnerSourceObserved name key world error value nameEq keyEq (LDivert actor) before afterState tag raw
    (\parent, component, same => case same of Refl impossible)
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before)) Refl of
    (fiber ** present) => previous actor fiber present
currentDomainOwnerAction name key world error value nameEq keyEq ordinal live (LLeave actor) before afterState tag raw previous observed found =
  case currentOwnerSourceObserved name key world error value nameEq keyEq (LLeave actor) before afterState tag raw
    (\parent, component, same => case same of Refl impossible)
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before)) Refl of
    (fiber ** present) => previous actor fiber present
currentDomainOwnerAction name key world error value nameEq keyEq ordinal live (LUnload actor) before afterState tag raw previous observed found =
  case currentOwnerSourceObserved name key world error value nameEq keyEq (LUnload actor) before afterState tag raw
    (\parent, component, same => case same of Refl impossible)
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before)) Refl of
    (fiber ** present) => previous actor fiber present

0 currentDomainAfterAction :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (ordinal : Nat) -> (live : GenerationEnvironment name) ->
  (action : Action name key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  ((selected : name) -> (fiber : Fiber name key value world error) ->
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry before) = Just fiber) ->
    (generation : RegistrationGeneration name ** lookupCurrentGeneration @{nameEq} selected live = Just generation)) ->
  (selected : name) -> (observed : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry afterState) = Just observed) ->
  (generation : RegistrationGeneration name ** lookupCurrentGeneration @{nameEq} selected
    (advanceGenerationEnvironment @{nameEq} ordinal action live) = Just generation)
currentDomainAfterAction name key world error value nameEq keyEq ordinal live action before afterState tag raw previous selected observed found =
  case decEq @{nameEq} selected (actionOwner action) of
    Yes same => case same of Refl => currentDomainOwnerAction name key world error value nameEq keyEq ordinal live action before afterState tag raw previous observed found
    No distinct =>
      case previous selected observed (trans (sym (registryLocalUpdateForeign nameEq selected (actionOwner action) distinct (registry before)
        (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action before afterState tag raw)))) found) of
        (generation ** current) => (generation ** trans (lookupAdvanceGenerationOther nameEq ordinal action selected distinct live) current)

0 currentDomainScanInvariant :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  (ordinal : Nat) -> (live : GenerationEnvironment name) ->
  (finalOrdinal : Nat) -> (finalLive : GenerationEnvironment name) ->
  GenerationTraceScan nameEq ordinal live trace finalOrdinal finalLive ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  ((selected : name) -> (fiber : Fiber name key value world error) ->
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry first) = Just fiber) ->
    (generation : RegistrationGeneration name ** lookupCurrentGeneration @{nameEq} selected live = Just generation)) ->
  (selected : name) -> (observed : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry finalState) = Just observed) ->
  (generation : RegistrationGeneration name ** lookupCurrentGeneration @{nameEq} selected finalLive = Just generation)
currentDomainScanInvariant name key world error value nameEq keyEq trace ordinal live finalOrdinal finalLive scan aligned previous =
  case aligned of
    AlignedEnd => case scan of GenerationTraceScanEnd => previous
    AlignedStep action tag checked rest alignedTail => case scan of
      GenerationTraceScanStep _ _ tail =>
        currentDomainScanInvariant name key world error value nameEq keyEq rest (S ordinal)
          (advanceGenerationEnvironment @{nameEq} ordinal action live) finalOrdinal finalLive tail alignedTail
          (currentDomainAfterAction name key world error value nameEq keyEq ordinal live action _ _ tag
            (checkedActionProjects nameEq keyEq action _ _ tag checked) previous)

||| Every actual endpoint fiber has a current generation in THIS exact scan.
||| Both state and scanner start empty; no endpoint-domain axiom is supplied.
export
0 currentDomainFromEmptyScan :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (finalOrdinal : Nat) -> (finalLive : GenerationEnvironment name) ->
  GenerationTraceScan nameEq Z [] trace finalOrdinal finalLive ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  (bindings (registry initial) = []) ->
  (selected : name) -> (observed : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry finalState) = Just observed) ->
  (generation : RegistrationGeneration name ** lookupCurrentGeneration @{nameEq} selected finalLive = Just generation)
currentDomainFromEmptyScan name key world error value nameEq keyEq {initial} trace finalOrdinal finalLive scan aligned empty =
  currentDomainScanInvariant name key world error value nameEq keyEq trace Z [] finalOrdinal finalLive scan aligned
    (\selected, fiber, found => case emptyRegistryProtocolRanked
      (emptyRegistrationProtocol {key = key} {value = value} {world = world} {error = error}) nameEq initial empty selected fiber found of
      (rank ** ranked) => case ranked of Refl impossible)

||| Predicate on the evaluator's ACTUAL result: failure imposes no obligation;
||| a successful result must contain its action owner. Used only for non-removal.
0 CurrentResultOwner :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (actor : name) -> Maybe (RuleTag, SystemState name key value world error) -> Type
CurrentResultOwner name key world error value nameEq actor Nothing = ()
CurrentResultOwner name key world error value nameEq actor (Just (tag, state)) =
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} actor (registry state) = Just fiber)

0 currentResultOwnerIf :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (actor : name) -> (condition : Bool) ->
  (yesResult, noResult : Maybe (RuleTag, SystemState name key value world error)) ->
  CurrentResultOwner name key world error value nameEq actor yesResult ->
  CurrentResultOwner name key world error value nameEq actor noResult ->
  CurrentResultOwner name key world error value nameEq actor (if condition then yesResult else noResult)
currentResultOwnerIf name key world error value nameEq actor True yesResult noResult yes no = yes
currentResultOwnerIf name key world error value nameEq actor False yesResult noResult yes no = no

0 currentResultOwnerMaybe :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (actor : name) -> (argument : Type) -> (observed : Maybe argument) ->
  (next : argument -> Maybe (RuleTag, SystemState name key value world error)) ->
  ((item : argument) -> CurrentResultOwner name key world error value nameEq actor (next item)) ->
  CurrentResultOwner name key world error value nameEq actor
    (case observed of Nothing => Nothing; Just item => next item)
currentResultOwnerMaybe name key world error value nameEq actor argument Nothing next valid = ()
currentResultOwnerMaybe name key world error value nameEq actor argument (Just item) next valid = valid item

0 currentResultOwnerEither :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (actor : name) -> (failure, success : Type) -> (observed : Either failure success) ->
  (onFailure : failure -> Maybe (RuleTag, SystemState name key value world error)) ->
  (onSuccess : success -> Maybe (RuleTag, SystemState name key value world error)) ->
  ((item : failure) -> CurrentResultOwner name key world error value nameEq actor (onFailure item)) ->
  ((item : success) -> CurrentResultOwner name key world error value nameEq actor (onSuccess item)) ->
  CurrentResultOwner name key world error value nameEq actor
    (case observed of Left item => onFailure item; Right item => onSuccess item)
currentResultOwnerEither name key world error value nameEq actor failure success (Left item) onFailure onSuccess leftValid rightValid = leftValid item
currentResultOwnerEither name key world error value nameEq actor failure success (Right item) onFailure onSuccess leftValid rightValid = rightValid item

0 currentResultOwnerReplace :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (actor : name) -> (source : Registry name key value world error) ->
  (old, next : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} actor source = Just old) -> (ambient : world) -> (tag : RuleTag) ->
  CurrentResultOwner name key world error value nameEq actor
    (Just (tag, MkSystemState ambient (replaceBinding @{nameEq} actor next source)))
currentResultOwnerReplace name key world error value nameEq actor source old next found ambient tag =
  (next ** lookupReplacedFiber @{nameEq} actor old next source found)

0 currentBeginOwner :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (actor : name) -> (before : SystemState name key value world error) ->
  (fiber : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} actor (registry before) = Just fiber) ->
  (observed : Maybe (View name (dependencies (componentDependencies (fiberComponent fiber))))) ->
  (targetFiber @{nameEq} @{keyEq} fiber (registry before) = observed) ->
  CurrentResultOwner name key world error value nameEq actor (applyAction @{nameEq} @{keyEq} (LBegin actor) before)
currentBeginOwner name key world error value nameEq keyEq actor before
  (MkFiber component parent retiredFlag table (Inactive Nothing)) found Nothing exact =
    rewrite found in rewrite exact in ()
currentBeginOwner name key world error value nameEq keyEq actor before
  (MkFiber component parent retiredFlag table (Inactive Nothing)) found (Just view) exact =
    rewrite found in rewrite exact in currentResultOwnerReplace name key world error value nameEq actor (registry before)
      (MkFiber component parent retiredFlag table (Inactive Nothing))
      (setFiberLifecycle (MkFiber component parent retiredFlag table (Inactive Nothing)) (Reloading (componentProgram component) id view))
      found (worldState before) LBeginTag
currentBeginOwner name key world error value nameEq keyEq actor before
  (MkFiber component parent retiredFlag table (Inactive (Just failure))) found observed exact = rewrite found in ()
currentBeginOwner name key world error value nameEq keyEq actor before
  (MkFiber component parent retiredFlag table (Reloading remaining accumulator view)) found observed exact = rewrite found in ()
currentBeginOwner name key world error value nameEq keyEq actor before
  (MkFiber component parent retiredFlag table (Active accumulator view)) found observed exact = rewrite found in ()
currentBeginOwner name key world error value nameEq keyEq actor before
  (MkFiber component parent retiredFlag table (Unloading accumulator view outcome)) found observed exact = rewrite found in ()

0 currentDivertOwner :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (actor : name) -> (before : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) -> (retiredFlag : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (accumulator : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before) =
    Just (MkFiber component parent retiredFlag table (Reloading remaining accumulator view))) ->
  (condition : Bool) ->
  (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Reloading remaining accumulator view)) (registry before)) view = condition) ->
  CurrentResultOwner name key world error value nameEq actor (applyAction @{nameEq} @{keyEq} (LDivert actor) before)
currentDivertOwner name key world error value nameEq keyEq actor before component parent retiredFlag table remaining accumulator view found True exact =
  rewrite found in rewrite exact in ()
currentDivertOwner name key world error value nameEq keyEq actor before component parent retiredFlag table remaining accumulator view found False exact =
  rewrite found in rewrite exact in currentResultOwnerReplace name key world error value nameEq actor (registry before)
    (MkFiber component parent retiredFlag table (Reloading remaining accumulator view))
    (setFiberLifecycle (MkFiber component parent retiredFlag table (Reloading remaining accumulator view)) (Unloading accumulator view Nothing))
    found (worldState before) LDivertTag

0 currentLeaveOwner :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (actor : name) -> (before : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) -> (retiredFlag : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (accumulator : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before) =
    Just (MkFiber component parent retiredFlag table (Active accumulator view))) ->
  (condition : Bool) ->
  (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Active accumulator view)) (registry before)) view = condition) ->
  CurrentResultOwner name key world error value nameEq actor (applyAction @{nameEq} @{keyEq} (LLeave actor) before)
currentLeaveOwner name key world error value nameEq keyEq actor before component parent retiredFlag table accumulator view found True exact =
  rewrite found in rewrite exact in ()
currentLeaveOwner name key world error value nameEq keyEq actor before component parent retiredFlag table accumulator view found False exact =
  rewrite found in rewrite exact in currentResultOwnerReplace name key world error value nameEq actor (registry before)
    (MkFiber component parent retiredFlag table (Active accumulator view))
    (setFiberLifecycle (MkFiber component parent retiredFlag table (Active accumulator view)) (Unloading accumulator view Nothing))
    found (worldState before) LLeaveTag

0 currentUnloadOwner :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (actor : name) -> (before : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) -> (retiredFlag : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (accumulator : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) -> (outcome : Maybe error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before) =
    Just (MkFiber component parent retiredFlag table (Unloading accumulator view outcome))) ->
  (condition : Bool) ->
  (relied {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before) = condition) ->
  CurrentResultOwner name key world error value nameEq actor (applyAction @{nameEq} @{keyEq} (LUnload actor) before)
currentUnloadOwner name key world error value nameEq keyEq actor before component parent retiredFlag table accumulator view outcome found True exact =
  rewrite found in rewrite exact in ()
currentUnloadOwner name key world error value nameEq keyEq actor before component parent retiredFlag table accumulator view outcome found False exact =
  rewrite found in rewrite exact in currentResultOwnerReplace name key world error value nameEq actor (registry before)
    (MkFiber component parent retiredFlag table (Unloading accumulator view outcome))
    (setFiberRuntime (MkFiber component parent retiredFlag table (Unloading accumulator view outcome))
      (localTable (accumulator (MkLocalState (worldState before) (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table)))))
      (Inactive outcome)) found
    (localWorld (accumulator (MkLocalState (worldState before) (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table))))) LUnloadTag

0 currentAdvanceEmptyOwner :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (actor : name) -> (before : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) -> (retiredFlag : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (accumulator : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before) =
    Just (MkFiber component parent retiredFlag table (Reloading [] accumulator view))) ->
  (condition : Bool) ->
  (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Reloading [] accumulator view)) (registry before)) view = condition) ->
  CurrentResultOwner name key world error value nameEq actor (applyAction @{nameEq} @{keyEq} (LAdvance actor) before)
currentAdvanceEmptyOwner name key world error value nameEq keyEq actor before component parent retiredFlag table accumulator view found True exact =
  rewrite found in rewrite exact in currentResultOwnerReplace name key world error value nameEq actor (registry before)
    (MkFiber component parent retiredFlag table (Reloading [] accumulator view))
    (setFiberLifecycle (MkFiber component parent retiredFlag table (Reloading [] accumulator view)) (Active accumulator view))
    found (worldState before) LFinishTag
currentAdvanceEmptyOwner name key world error value nameEq keyEq actor before component parent retiredFlag table accumulator view found False exact =
  rewrite found in rewrite exact in currentResultOwnerReplace name key world error value nameEq actor (registry before)
    (MkFiber component parent retiredFlag table (Reloading [] accumulator view))
    (setFiberLifecycle (MkFiber component parent retiredFlag table (Reloading [] accumulator view)) (Unloading accumulator view Nothing))
    found (worldState before) LDivertTag

0 currentAdvanceOutcomeOwner :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (actor : name) -> (before : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) -> (retiredFlag : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (accumulator : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before) =
    Just (MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view))) ->
  (capability : DepValues key value (dependencies (componentDependencies component))) ->
  (resolveCommittedValues {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} (dependencies (componentDependencies component)) view (registry before) = Just capability) ->
  (outcome : Either error (LocalState key value world (componentProvisions component),
    LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
  (runStepEffect step capability (MkLocalState (worldState before) (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table))) = outcome) ->
  (condition : Bool) ->
  (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view)) (registry before)) view = condition) ->
  CurrentResultOwner name key world error value nameEq actor (applyAction @{nameEq} @{keyEq} (LAdvance actor) before)
currentAdvanceOutcomeOwner name key world error value nameEq keyEq actor before component parent retiredFlag table step rest accumulator view found capability resolved (Left failure) ran condition exact =
  rewrite found in rewrite resolved in rewrite ran in currentResultOwnerReplace name key world error value nameEq actor (registry before)
    (MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view))
    (setFiberLifecycle (MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view)) (Unloading accumulator view (Just failure)))
    found (worldState before) LRaiseTag
currentAdvanceOutcomeOwner name key world error value nameEq keyEq actor before component parent retiredFlag table step [] accumulator view found capability resolved (Right (localAfter, undo)) ran True exact =
  rewrite found in rewrite resolved in rewrite ran in rewrite exact in currentResultOwnerReplace name key world error value nameEq actor (registry before)
    (MkFiber component parent retiredFlag table (Reloading [step] accumulator view))
    (setFiberRuntime (MkFiber component parent retiredFlag table (Reloading [step] accumulator view)) (localTable localAfter)
      (Active (pushLocalUndo @{keyEq} (componentProvisions component) accumulator undo) view)) found (localWorld localAfter) LFinishTag
currentAdvanceOutcomeOwner name key world error value nameEq keyEq actor before component parent retiredFlag table step (next :: later) accumulator view found capability resolved (Right (localAfter, undo)) ran True exact =
  rewrite found in rewrite resolved in rewrite ran in rewrite exact in currentResultOwnerReplace name key world error value nameEq actor (registry before)
    (MkFiber component parent retiredFlag table (Reloading (step :: next :: later) accumulator view))
    (setFiberRuntime (MkFiber component parent retiredFlag table (Reloading (step :: next :: later) accumulator view)) (localTable localAfter)
      (Reloading (next :: later) (pushLocalUndo @{keyEq} (componentProvisions component) accumulator undo) view)) found (localWorld localAfter) LIterTag
currentAdvanceOutcomeOwner name key world error value nameEq keyEq actor before component parent retiredFlag table step rest accumulator view found capability resolved (Right (localAfter, undo)) ran False exact =
  rewrite found in rewrite resolved in rewrite ran in rewrite exact in currentResultOwnerReplace name key world error value nameEq actor (registry before)
    (MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view))
    (setFiberRuntime (MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view)) (localTable localAfter)
      (Unloading (pushLocalUndo @{keyEq} (componentProvisions component) accumulator undo) view Nothing)) found (localWorld localAfter) LDivertTag

0 currentAdvanceResolvedOwner :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (actor : name) -> (before : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) -> (retiredFlag : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (accumulator : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before) =
    Just (MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view))) ->
  (observed : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
  (resolveCommittedValues {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies component)) view (registry before) = observed) ->
  CurrentResultOwner name key world error value nameEq actor (applyAction @{nameEq} @{keyEq} (LAdvance actor) before)
currentAdvanceResolvedOwner name key world error value nameEq keyEq actor before component parent retiredFlag table step rest accumulator view found Nothing exact =
  rewrite found in rewrite exact in ()
currentAdvanceResolvedOwner name key world error value nameEq keyEq actor before component parent retiredFlag table step rest accumulator view found (Just capability) exact =
  currentAdvanceOutcomeOwner name key world error value nameEq keyEq actor before component parent retiredFlag table step rest accumulator view found capability exact
    (runStepEffect step capability (MkLocalState (worldState before) (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (ownedValues table)))) Refl
    (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view)) (registry before)) view) Refl

||| All successful lifecycle branches retain their actor in the actual target.
0 currentLifecycleResultOwner :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (action : Action name key value world error) -> (isLifecycleAction action = True) ->
  (before : SystemState name key value world error) -> (fiber : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} (actionOwner action) (registry before) = Just fiber) ->
  CurrentResultOwner name key world error value nameEq (actionOwner action) (applyAction @{nameEq} @{keyEq} action before)
currentLifecycleResultOwner name key world error value nameEq keyEq (OInsert actor parent component) lifecycle before fiber found = case lifecycle of Refl impossible
currentLifecycleResultOwner name key world error value nameEq keyEq (ORetire actor) lifecycle before fiber found = case lifecycle of Refl impossible
currentLifecycleResultOwner name key world error value nameEq keyEq (ORemove actor) lifecycle before fiber found = case lifecycle of Refl impossible
currentLifecycleResultOwner name key world error value nameEq keyEq (LBegin actor) lifecycle before fiber found =
  currentBeginOwner name key world error value nameEq keyEq actor before fiber found
    (targetFiber @{nameEq} @{keyEq} fiber (registry before)) Refl
currentLifecycleResultOwner name key world error value nameEq keyEq (LAdvance actor) lifecycle before
  (MkFiber component parent retiredFlag table (Inactive outcome)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LAdvance actor) lifecycle before
  (MkFiber component parent retiredFlag table (Active accumulator view)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LAdvance actor) lifecycle before
  (MkFiber component parent retiredFlag table (Unloading accumulator view outcome)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LDivert actor) lifecycle before
  (MkFiber component parent retiredFlag table (Inactive outcome)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LDivert actor) lifecycle before
  (MkFiber component parent retiredFlag table (Active accumulator view)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LDivert actor) lifecycle before
  (MkFiber component parent retiredFlag table (Unloading accumulator view outcome)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LLeave actor) lifecycle before
  (MkFiber component parent retiredFlag table (Inactive outcome)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LLeave actor) lifecycle before
  (MkFiber component parent retiredFlag table (Reloading remaining accumulator view)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LLeave actor) lifecycle before
  (MkFiber component parent retiredFlag table (Unloading accumulator view outcome)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LUnload actor) lifecycle before
  (MkFiber component parent retiredFlag table (Inactive outcome)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LUnload actor) lifecycle before
  (MkFiber component parent retiredFlag table (Reloading remaining accumulator view)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LUnload actor) lifecycle before
  (MkFiber component parent retiredFlag table (Active accumulator view)) found = rewrite found in ()
currentLifecycleResultOwner name key world error value nameEq keyEq (LAdvance actor) lifecycle before
  (MkFiber component parent retiredFlag table (Reloading [] accumulator view)) found =
    currentAdvanceEmptyOwner name key world error value nameEq keyEq actor before component parent retiredFlag table accumulator view found
      (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Reloading [] accumulator view)) (registry before)) view) Refl
currentLifecycleResultOwner name key world error value nameEq keyEq (LAdvance actor) lifecycle before
  (MkFiber component parent retiredFlag table (Reloading (step :: rest) accumulator view)) found =
    currentAdvanceResolvedOwner name key world error value nameEq keyEq actor before component parent retiredFlag table step rest accumulator view found
      (resolveCommittedValues {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies component)) view (registry before)) Refl
currentLifecycleResultOwner name key world error value nameEq keyEq (LDivert actor) lifecycle before
  (MkFiber component parent retiredFlag table (Reloading remaining accumulator view)) found =
    currentDivertOwner name key world error value nameEq keyEq actor before component parent retiredFlag table remaining accumulator view found
      (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Reloading remaining accumulator view)) (registry before)) view) Refl
currentLifecycleResultOwner name key world error value nameEq keyEq (LLeave actor) lifecycle before
  (MkFiber component parent retiredFlag table (Active accumulator view)) found =
    currentLeaveOwner name key world error value nameEq keyEq actor before component parent retiredFlag table accumulator view found
      (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Active accumulator view)) (registry before)) view) Refl
currentLifecycleResultOwner name key world error value nameEq keyEq (LUnload actor) lifecycle before
  (MkFiber component parent retiredFlag table (Unloading accumulator view outcome)) found =
    currentUnloadOwner name key world error value nameEq keyEq actor before component parent retiredFlag table accumulator view outcome found
      (relied {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} actor (registry before)) Refl

export
0 currentLifecycleTargetPresent :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (action : Action name key value world error) -> (isLifecycleAction action = True) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} (actionOwner action) (registry afterState) = Just fiber)
currentLifecycleTargetPresent name key world error value nameEq keyEq action lifecycle before afterState tag raw =
  case currentOwnerSourceObserved name key world error value nameEq keyEq action before afterState tag raw
    (\parent, component, same => case trans (sym (cong isLifecycleAction same)) lifecycle of Refl impossible)
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} (actionOwner action) (registry before)) Refl of
    (fiber ** found) => replace {p = CurrentResultOwner name key world error value nameEq (actionOwner action)} raw
      (currentLifecycleResultOwner name key world error value nameEq keyEq action lifecycle before fiber found)

0 currentRetireViewPresent :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (actor : name) -> (ambient : world) -> (source : Registry name key value world error) ->
  (tag : RuleTag) -> (afterState : SystemState name key value world error) ->
  RetireSuccessView name key world error value nameEq actor ambient source tag afterState ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} actor (registry afterState) = Just fiber)
currentRetireViewPresent name key world error value nameEq actor ambient source _ _ (MkRetireSuccessView old found) =
  (retireFiber old ** lookupReplacedFiber @{nameEq} actor old (retireFiber old) source found)

0 currentOwnerFiberAfterAction :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (ordinal : Nat) -> (live : GenerationEnvironment name) -> GenerationEnvironmentNamesUnique live ->
  (action : Action name key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} (actionOwner action) (advanceGenerationEnvironment @{nameEq} ordinal action live) = Just generation) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} (actionOwner action) (registry afterState) = Just fiber)
currentOwnerFiberAfterAction name key world error value nameEq keyEq ordinal live unique (OInsert actor parent component) before afterState tag raw generation current =
  (freshFiber component parent ** oInsertResultLookup nameEq keyEq actor parent component before afterState tag raw)
currentOwnerFiberAfterAction name key world error value nameEq keyEq ordinal live unique (ORetire actor) (MkSystemState ambient source) afterState tag raw generation current =
  currentRetireViewPresent name key world error value nameEq actor ambient source tag afterState
    (retireSuccessView nameEq keyEq actor ambient source tag afterState raw)
currentOwnerFiberAfterAction name key world error value nameEq keyEq ordinal live unique (ORemove actor) before afterState tag raw generation current =
  case trans (sym (lookupDeleteCurrentSelf nameEq actor live unique)) current of Refl impossible
currentOwnerFiberAfterAction name key world error value nameEq keyEq ordinal live unique (LBegin actor) before afterState tag raw generation current =
  currentLifecycleTargetPresent name key world error value nameEq keyEq (LBegin actor) Refl before afterState tag raw
currentOwnerFiberAfterAction name key world error value nameEq keyEq ordinal live unique (LAdvance actor) before afterState tag raw generation current =
  currentLifecycleTargetPresent name key world error value nameEq keyEq (LAdvance actor) Refl before afterState tag raw
currentOwnerFiberAfterAction name key world error value nameEq keyEq ordinal live unique (LDivert actor) before afterState tag raw generation current =
  currentLifecycleTargetPresent name key world error value nameEq keyEq (LDivert actor) Refl before afterState tag raw
currentOwnerFiberAfterAction name key world error value nameEq keyEq ordinal live unique (LLeave actor) before afterState tag raw generation current =
  currentLifecycleTargetPresent name key world error value nameEq keyEq (LLeave actor) Refl before afterState tag raw
currentOwnerFiberAfterAction name key world error value nameEq keyEq ordinal live unique (LUnload actor) before afterState tag raw generation current =
  currentLifecycleTargetPresent name key world error value nameEq keyEq (LUnload actor) Refl before afterState tag raw

0 currentFiberAfterAction :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (ordinal : Nat) -> (live : GenerationEnvironment name) -> GenerationEnvironmentNamesUnique live ->
  (action : Action name key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  ((selected : name) -> (generation : RegistrationGeneration name) ->
    (lookupCurrentGeneration @{nameEq} selected live = Just generation) ->
    (fiber : Fiber name key value world error **
      lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
        @{nameEq} selected (registry before) = Just fiber)) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected (advanceGenerationEnvironment @{nameEq} ordinal action live) = Just generation) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry afterState) = Just fiber)
currentFiberAfterAction name key world error value nameEq keyEq ordinal live unique action before afterState tag raw previous selected generation current =
  case decEq @{nameEq} selected (actionOwner action) of
    Yes same => case same of Refl => currentOwnerFiberAfterAction name key world error value nameEq keyEq ordinal live unique action before afterState tag raw generation current
    No distinct => case previous selected generation (trans (sym (lookupAdvanceGenerationOther nameEq ordinal action selected distinct live)) current) of
      (fiber ** found) => (fiber ** trans (registryLocalUpdateForeign nameEq selected (actionOwner action) distinct (registry before)
        (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action before afterState tag raw))) found)

0 currentFiberScanInvariant :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  (ordinal : Nat) -> (live : GenerationEnvironment name) -> GenerationEnvironmentNamesUnique live ->
  (finalOrdinal : Nat) -> (finalLive : GenerationEnvironment name) ->
  GenerationTraceScan nameEq ordinal live trace finalOrdinal finalLive ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  ((selected : name) -> (generation : RegistrationGeneration name) ->
    (lookupCurrentGeneration @{nameEq} selected live = Just generation) ->
    (fiber : Fiber name key value world error **
      lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
        @{nameEq} selected (registry first) = Just fiber)) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected finalLive = Just generation) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry finalState) = Just fiber)
currentFiberScanInvariant name key world error value nameEq keyEq trace ordinal live unique finalOrdinal finalLive scan aligned previous =
  case aligned of
    AlignedEnd => case scan of GenerationTraceScanEnd => previous
    AlignedStep action tag checked rest alignedTail => case scan of
      GenerationTraceScanStep _ _ tail =>
        currentFiberScanInvariant name key world error value nameEq keyEq rest (S ordinal)
          (advanceGenerationEnvironment @{nameEq} ordinal action live) (advanceGenerationEnvironmentPreservesUnique nameEq ordinal action live unique)
          finalOrdinal finalLive tail alignedTail
          (currentFiberAfterAction name key world error value nameEq keyEq ordinal live unique action _ _ tag
            (checkedActionProjects nameEq keyEq action _ _ tag checked) previous)

||| A current generation in the original empty scan denotes an actual endpoint
||| fiber. This reverse domain direction needs no original raw-name uniqueness.
export
0 currentFiberFromEmptyScan :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> (finalOrdinal : Nat) -> (finalLive : GenerationEnvironment name) ->
  GenerationTraceScan nameEq Z [] trace finalOrdinal finalLive ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected finalLive = Just generation) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry finalState) = Just fiber)
currentFiberFromEmptyScan name key world error value nameEq keyEq trace finalOrdinal finalLive scan aligned =
  currentFiberScanInvariant name key world error value nameEq keyEq trace Z [] UniqueNil finalOrdinal finalLive scan aligned
    (\selected, generation, current => case current of Refl impossible)

0 supportSolutionPresentObserved :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) -> (candidate : name -> Bool) ->
  SupportSolution @{nameEq} @{keyEq} {name = name} {key = key} {value = value} {world = world} {error = error} candidate state ->
  (selected : name) -> (candidate selected = True) ->
  (observed : Maybe (Fiber name key value world error)) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} selected (registry state) = observed) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} selected (registry state) = Just fiber)
supportSolutionPresentObserved name key world error value nameEq keyEq state candidate solution selected supported Nothing exact =
  case trans (sym supported) (trans (solution selected)
    (the (supportClause {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} candidate selected state = False)
      (rewrite exact in Refl))) of Refl impossible
supportSolutionPresentObserved name key world error value nameEq keyEq state candidate solution selected supported (Just fiber) exact =
  (fiber ** exact)

export
0 computedSupportPresent :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) -> (selected : name) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected state = True) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} selected (registry state) = Just fiber)
computedSupportPresent name key world error value nameEq keyEq state selected supported =
  supportSolutionPresentObserved name key world error value nameEq keyEq state
    (\actor => isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} actor state)
    (supportSetIsSolution nameEq keyEq state) selected supported
    (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} selected (registry state)) Refl

||| Producer API for authentic births through one actual observed index action.
export
0 currentBirthActionProgress :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (global : Transitions initial finalState) -> (ordinal : Nat) ->
  (live : GenerationEnvironment name) -> (action : Action name key value world error) ->
  (occurrence : LocatedActionOccurrence action global) ->
  (locatedActionOrdinal occurrence = ordinal) ->
  ((selected : name) -> (generation : RegistrationGeneration name) ->
    Elem (selected, generation) live -> CurrentGenerationBirth name key world error value global selected generation) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  Elem (selected, generation) (advanceGenerationEnvironment @{nameEq} ordinal action live) ->
  CurrentGenerationBirth name key world error value global selected generation
currentBirthActionProgress name key world error value nameEq global ordinal live action occurrence exact previous =
  currentBirthAfterAction name key world error value nameEq global ordinal live action occurrence exact previous

||| Pure Boolean projection for single-state support closure, not O18 transport.
0 supportMiddleConjunctTrue : (left, middle, right : Bool) ->
  left && middle && right = True -> middle = True
supportMiddleConjunctTrue False middle right exact = case exact of Refl impossible
supportMiddleConjunctTrue True False right exact = case exact of Refl impossible
supportMiddleConjunctTrue True True right exact = Refl

||| A supported child has a supported parent in the SAME support solution.
0 supportSolutionParent :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) -> (candidate : name -> Bool) ->
  SupportSolution @{nameEq} @{keyEq} {name = name} {key = key} {value = value} {world = world} {error = error} candidate state ->
  (selected : name) -> (observed : Fiber name key value world error) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry state) = Just observed ->
  (parent : name) -> fiberParent observed = ChildOf parent -> candidate selected = True -> candidate parent = True
supportSolutionParent name key world error value nameEq keyEq state candidate solution selected observed found parent parentExact supported =
  supportMiddleConjunctTrue (not (retired observed)) (candidate parent) (allList (\wanted => providerFromPredicate {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} wanted candidate (registryFibers (registry state))) (dependencies (componentDependencies (fiberComponent observed))))
    (trans (sym (the
      (supportClause {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} candidate selected state =
        (not (retired observed) && candidate parent && (allList (\wanted => providerFromPredicate {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} wanted candidate (registryFibers (registry state))) (dependencies (componentDependencies (fiberComponent observed))))))
      (rewrite found in rewrite parentExact in Refl)))
      (trans (sym (solution selected)) supported))

||| Executable computed support is parent-closed within this one endpoint.
export
0 computedSupportParent :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) -> (selected : name) ->
  (observed : Fiber name key value world error) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry state) = Just observed ->
  (parent : name) -> fiberParent observed = ChildOf parent ->
  isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected state = True ->
  isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} parent state = True
computedSupportParent name key world error value nameEq keyEq state selected observed found parent parentExact supported =
  supportSolutionParent name key world error value nameEq keyEq state
    (\actor => isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} actor state)
    (supportSetIsSolution nameEq keyEq state) selected observed found parent parentExact supported

0 computedSupportRetiredObserved :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) -> (selected : name) ->
  (fiber : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry state) = Just fiber) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected state = True) ->
  (flag : Bool) -> (retired fiber = flag) -> (retired fiber = False)
computedSupportRetiredObserved name key world error value nameEq keyEq state selected fiber found supported False flagExact = flagExact
computedSupportRetiredObserved name key world error value nameEq keyEq state selected fiber found supported True flagExact =
  case trans (sym supported) (trans (supportSetIsSolution nameEq keyEq state selected)
    (the (supportClause {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} @{keyEq}
      (\actor => isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} actor state)
      selected state = False) (rewrite found in rewrite flagExact in Refl))) of Refl impossible

||| Single-endpoint support excludes retirement, directly from its fixed point.
export
0 computedSupportNotRetired :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (state : SystemState name key value world error) -> (selected : name) ->
  (fiber : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry state) = Just fiber) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected state = True) ->
  (retired fiber = False)
computedSupportNotRetired name key world error value nameEq keyEq state selected fiber found supported =
  computedSupportRetiredObserved name key world error value nameEq keyEq state selected fiber found supported (retired fiber) Refl
