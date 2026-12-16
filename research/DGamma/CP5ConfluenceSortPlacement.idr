module DGamma.CP5ConfluenceSortPlacement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryLifecycleCore
import DGamma.CP4DeletionBoundaryRetained
import DGamma.CP4DeletionSelectedForeignControlCore
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total

||| A successful insertion observes both freshness and the declared provision
||| guard at its actual source. A retired binding still counts in this guard.
export
0 sortInsertSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} (OInsert actor parent component) before = Just (tag, after) ->
  (lookupFiber {key} {value} {world} {error} @{nameEq} actor (registry before) = Nothing,
   provisionsDisjointFrom {value} {world} {error} @{keyEq} (componentProvisions component) (bindings (registry before)) = True)
sortInsertSource {value} {world} {error} nameEq keyEq actor parent component (MkSystemState ambient source) after tag raw
  with (parentPresent @{nameEq} parent source &&
    provisionsDisjointFrom {value} {world} {error} @{keyEq} (componentProvisions component) (bindings source)) proof guards
  sortInsertSource {value} {world} {error} nameEq keyEq actor parent component (MkSystemState ambient source) after tag raw | False =
    void (nothingIsNotJust raw)
  sortInsertSource {value} {world} {error} nameEq keyEq actor parent component (MkSystemState ambient source) after tag raw | True
    with (setFresh @{nameEq} actor (freshFiber component parent) source) proof insertion
    sortInsertSource {value} {world} {error} nameEq keyEq actor parent component (MkSystemState ambient source) after tag raw | True | Nothing =
      void (nothingIsNotJust raw)
    sortInsertSource {value} {world} {error} nameEq keyEq actor parent component (MkSystemState ambient source) after tag raw | True | Just applied =
      (setFreshAbsent nameEq actor (freshFiber component parent) source applied insertion,
       boolAndRight (parentPresent @{nameEq} parent source)
         (provisionsDisjointFrom {value} {world} {error} @{keyEq} (componentProvisions component) (bindings source)) guards)

||| A present binding is traced back to the checked insertion of its exact
||| static fields, not just some insertion sharing the raw name.
0 SortStaticBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> Registry name key value world error -> Type
SortStaticBirths nameEq trace fibers =
  (actor : name) -> (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor fibers = Just fiber ->
  LocatedActionOccurrence (OInsert actor (fiberParent fiber) (fiberComponent fiber)) trace

0 sortStaticBirthUpdate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} ->
  (action : Action name key value world error) ->
  (before, after : SystemState name key value world error) -> (tag : RuleTag) ->
  (raw : applyAction @{nameEq} @{keyEq} action before = Just (tag, after)) ->
  LocatedActionOccurrence action trace ->
  {target : Registry name key value world error} ->
  RegistryLocalUpdate name key world error value nameEq (actionOwner action) (registry before) target ->
  target = registry after ->
  SortStaticBirths nameEq trace (registry before) -> SortStaticBirths nameEq trace target
sortStaticBirthUpdate nameEq keyEq {trace} action before after tag raw occurrence
  update targetEq previous selected fiber found with (decEq @{nameEq} selected (actionOwner action))
  sortStaticBirthUpdate nameEq keyEq {trace} action before after tag raw occurrence
    update targetEq previous selected fiber found | No different =
      previous selected fiber (trans (sym (registryLocalUpdateForeign nameEq selected (actionOwner action)
        different (registry before) update)) found)
  sortStaticBirthUpdate nameEq keyEq {trace} action before after tag raw occurrence
    (LocalInsert next absent) targetEq previous _ fiber found | Yes Refl =
      case rawAbsentOwnerInsertion name key world error value nameEq keyEq action before after tag raw absent of
        (parent ** (component ** inserted)) =>
          replace {p = \f => LocatedActionOccurrence (OInsert (actionOwner action) (fiberParent f) (fiberComponent f)) trace}
            (justInjective (trans (sym (oInsertResultLookup nameEq keyEq (actionOwner action) parent component
              before after tag (replace {p = \act => applyAction @{nameEq} @{keyEq} act before = Just (tag, after)} inserted raw)))
              (trans (sym (cong (lookupFiber @{nameEq} (actionOwner action)) targetEq)) found)))
            (replace {p = \act => LocatedActionOccurrence act trace} inserted occurrence)
  sortStaticBirthUpdate nameEq keyEq {trace} action before after tag raw occurrence
    (LocalReplace next {oldFiber} {oldFound} {staticComponent} {staticParent}) targetEq previous _ fiber found | Yes Refl =
      replace {p = \f => LocatedActionOccurrence (OInsert (actionOwner action) (fiberParent f) (fiberComponent f)) trace}
        (justInjective (trans (sym (lookupReplacedFiber (actionOwner action) oldFiber next (registry before) oldFound)) found))
        (replace {p = \p => LocatedActionOccurrence (OInsert (actionOwner action) p (fiberComponent next)) trace}
          (sym staticParent)
          (replace {p = \c => LocatedActionOccurrence (OInsert (actionOwner action) (fiberParent oldFiber) c) trace}
            (sym staticComponent) (previous (actionOwner action) oldFiber oldFound)))
  sortStaticBirthUpdate nameEq keyEq {trace} action before after tag raw occurrence
    LocalDelete targetEq previous _ fiber found | Yes Refl =
      void (nothingIsNotJust (trans (sym (DGamma.CP4DeletionSelectedOwn.lookupDeleteSelf @{nameEq}
        (actionOwner action) (registry before))) found))

0 sortStaticBirthScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final, first, last : SystemState name key value world error} ->
  (trace : Transitions initial final) ->
  (segment : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq segment ->
  ((action : Action name key value world error) -> LocatedActionOccurrence action segment ->
    LocatedActionOccurrence action trace) ->
  SortStaticBirths nameEq trace (registry first) -> SortStaticBirths nameEq trace (registry last)
sortStaticBirthScan nameEq keyEq trace NoTransitions AlignedEnd include previous = previous
sortStaticBirthScan nameEq keyEq trace (MoreTransitions {middle} step rest) aligned include previous =
  case aligned of
    AlignedStep action tag checked _ tailAligned =>
      sortStaticBirthScan nameEq keyEq trace rest tailAligned
        (\label, occurrence => include label (case occurrence of
          MkLocatedActionOccurrence before after prior located later exact decomposition =>
            MkLocatedActionOccurrence before after
              (MoreTransitions (Fired nameEq keyEq action tag checked) prior) located later exact
              (cong (MoreTransitions (Fired nameEq keyEq action tag checked)) decomposition)))
        (sortStaticBirthUpdate nameEq keyEq action _ middle tag
          (checkedActionProjects nameEq keyEq action _ middle tag checked)
          (include action (MkLocatedActionOccurrence _ middle NoTransitions
            (Fired nameEq keyEq action tag checked) rest Refl Refl))
          (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action _ middle tag
            (checkedActionProjects nameEq keyEq action _ middle tag checked))) Refl previous)

||| From empty, every resident fiber has its exact birth on the actual prefix.
export
0 sortStaticBirthFromEmpty :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  bindings (registry first) = [] ->
  (actor : name) -> (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry last) = Just fiber ->
  LocatedActionOccurrence (OInsert actor (fiberParent fiber) (fiberComponent fiber)) trace
sortStaticBirthFromEmpty nameEq keyEq {first = MkSystemState ambient (MkCoeffectContext entries keys)} trace aligned empty =
  sortStaticBirthScan nameEq keyEq trace trace aligned (\_, occurrence => occurrence)
    (\actor, fiber, found => void (nothingIsNotJust (trans (sym (cong (lookupEntries @{nameEq} actor) empty)) found)))

0 sortOccurrenceBound :
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {action : Action name key value world error} ->
  (location : LocatedActionOccurrence action trace) ->
  LT (locatedActionOrdinal location) (transitionCount trace)
sortOccurrenceBound {trace}
  (MkLocatedActionOccurrence before after prior step later exact decomposition) =
    replace {p = \t => LT (transitionCount prior) (transitionCount t)} decomposition
      (headBeforeEnd prior step later)
  where
    0 headBeforeEnd : {start, cut, next, end : SystemState name key value world error} ->
      (earlier : Transitions start cut) -> (step : Transition cut next) -> (later : Transitions next end) ->
      LT (transitionCount earlier) (transitionCount (appendTransitions earlier (MoreTransitions step later)))
    headBeforeEnd NoTransitions step later = LTESucc LTEZero
    headBeforeEnd (MoreTransitions _ tail) step later = LTESucc (headBeforeEnd tail step later)

0 sortLiftPrefixBirth :
  {first, cut, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {action : Action name key value world error} ->
  (prior : Transitions first cut) -> (later : Transitions cut last) ->
  appendTransitions prior later = trace ->
  LocatedActionOccurrence action prior ->
  (birth : LocatedActionOccurrence action trace ** LT (locatedActionOrdinal birth) (transitionCount prior))
sortLiftPrefixBirth prior later decomposition
  loc@(MkLocatedActionOccurrence before after earlier step tail exact split) =
    (MkLocatedActionOccurrence before after earlier step (appendTransitions tail later) exact
      (trans (sym (appendTransitionsAssociative earlier (MoreTransitions step tail) later))
        (trans (cong (\segment => appendTransitions segment later) split) decomposition)) **
      sortOccurrenceBound loc)

||| A lifecycle action requires an existing owner. Its actual prefix has a
||| birth for that owner, which uniqueness identifies with the given birth.
export
0 sortBirthBeforeLifecycle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  {owner : name} -> {parent : Parent name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert owner parent component) trace) ->
  {action : Action name key value world error} ->
  (occurrence : LocatedActionOccurrence action trace) ->
  isLifecycleAction action = True -> actionOwner action = owner ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal occurrence)
sortBirthBeforeLifecycle nameEq keyEq trace aligned empty unique {owner} {parent} {component}
  birth {action} occurrence lifecycle actorExact =
  case lifecycleOwnerPresent nameEq keyEq action lifecycle (actionBeforeState occurrence)
    (actionAfterState occurrence) (transitionTag (locatedTransition occurrence))
    (retirementAlignedLocatedRaw name key world error value nameEq keyEq trace aligned action occurrence) of
    (fiber ** found) => case sortLiftPrefixBirth (beforeActionOccurrence occurrence)
        (MoreTransitions (locatedTransition occurrence) (afterActionOccurrence occurrence))
        (actionOccurrenceDecomposition occurrence)
        (sortStaticBirthFromEmpty nameEq keyEq (beforeActionOccurrence occurrence)
          (fst (alignedAppendSplit (beforeActionOccurrence occurrence)
            (MoreTransitions (locatedTransition occurrence) (afterActionOccurrence occurrence))
            (replace {p = AlignedTransitions name key world error value nameEq keyEq}
              (sym (actionOccurrenceDecomposition occurrence)) aligned))) empty owner fiber
          (replace {p = \n => lookupFiber @{nameEq} n (registry (actionBeforeState occurrence)) = Just fiber} actorExact found)) of
      (earlier ** precedes) =>
        replace {p = \n => LT n (locatedActionOrdinal occurrence)}
          (uniqueInsertionPosition unique owner (fiberParent fiber) parent (fiberComponent fiber) component earlier birth) precedes

||| Annotate the actual prefix; no availability snapshots are supplied by
||| the strategy. Every annotation is indexed by the state it observes.
public export
0 sortAvailabilityTrail :
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> AvailabilityTrace name key world error value trace
sortAvailabilityTrail {first} NoTransitions = AvailabilityEnd first
sortAvailabilityTrail {first} (MoreTransitions step rest) =
  AvailabilityStep first step rest (sortAvailabilityTrail rest)

0 sortRootCutAtEnd :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (component : Component key value world error) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  rootDeclaredProvisionsFree name key world error value keyEq component last = True ->
  rootCutCompatible name key world error value nameEq keyEq component
    (transitionCount trace) (sortAvailabilityTrail trace) = True
sortRootCutAtEnd nameEq keyEq component NoTransitions available = available
sortRootCutAtEnd nameEq keyEq component (MoreTransitions _ rest) available =
  sortRootCutAtEnd nameEq keyEq component rest available

||| The only placement premise for a terminal trace: no root insertion has
||| a preceding compatible cut on its own actual trail. Births, freshness,
||| support transport and the existence of the current cut are all derived.
public export
0 SortEarliestRoots :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> Type
SortEarliestRoots nameEq keyEq trace =
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
  (earlier : Nat) -> LT earlier (locatedActionOrdinal birth) ->
  rootCutCompatible name key world error value nameEq keyEq component earlier
    (sortAvailabilityTrail (beforeActionOccurrence birth)) = False

0 sortLocatedInsertSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  {actor : name} -> {parent : Parent name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert actor parent component) trace) ->
  (lookupFiber {key} {value} {world} {error} @{nameEq} actor (registry (actionBeforeState birth)) = Nothing,
   rootDeclaredProvisionsFree name key world error value keyEq component (actionBeforeState birth) = True)
sortLocatedInsertSource nameEq keyEq trace aligned {actor} {parent} {component} birth =
  sortInsertSource nameEq keyEq actor parent component (actionBeforeState birth) (actionAfterState birth)
    (transitionTag (locatedTransition birth))
    (retirementAlignedLocatedRaw name key world error value nameEq keyEq trace aligned
      (OInsert actor parent component) birth)

0 sortCompleteRootPlacement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  SortEarliestRoots nameEq keyEq trace ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) trace) ->
  EarliestAvailableRootBirth name key world error value nameEq keyEq trace root component birth
sortCompleteRootPlacement nameEq keyEq trace aligned earliest {component} birth =
  MkEarliestAvailableRootBirth (sortAvailabilityTrail (beforeActionOccurrence birth))
    (sortRootCutAtEnd nameEq keyEq component (beforeActionOccurrence birth)
      (snd (sortLocatedInsertSource nameEq keyEq trace aligned birth)))
    (earliest birth)

0 sortChildPlacementAtBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  {child, parent : name} -> {component : Component key value world error} ->
  LocatedActionOccurrence (OInsert child (ChildOf parent) component) trace ->
  (component : Component key value world error **
    birth : LocatedGeneratedRegistration child parent component trace **
    (lookupFiber {key} {value} {world} {error} @{nameEq} child (registry (registrationBefore birth)) = Nothing,
     (action : Action name key value world error) ->
     (lifecycle : LocatedActionOccurrence action trace) ->
     isLifecycleAction action = True -> actionOwner action = child ->
     LT (registrationOrdinal birth) (locatedActionOrdinal lifecycle)))
sortChildPlacementAtBirth nameEq keyEq trace aligned empty unique {component}
  birth@(MkLocatedActionOccurrence before after prior step later exact decomposition) =
  (component ** MkLocatedGeneratedRegistration before after prior step later exact decomposition **
    (fst (sortLocatedInsertSource nameEq keyEq trace aligned birth),
     \action, lifecycle => sortBirthBeforeLifecycle nameEq keyEq trace aligned empty unique birth lifecycle))

0 sortRelatedFiberParent :
  {left, right : Fiber name key value world error} ->
  FiberControlRelated left right -> fiberParent left = fiberParent right
sortRelatedFiberParent (FibersControlRelated _ _ _ _ _ _ _ _ same _ _) = same

||| Recover all generation fields on the reached trace. Local sorting progress
||| only supplies the no-earlier-compatible-cut condition, not placement or
||| any generation witness. The current child parent comes from the actual
||| replay endpoint, and the birth scan retains that exact parent and program.
export
0 sortInputPlacement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, originalFinal, last : SystemState name key value world error} ->
  {original : Transitions first originalFinal} ->
  (trace : Transitions first last) -> (actors : List name) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  bindings (registry first) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  SameExternalOrchestration nameEq original trace ->
  ControlEquivalent name key world error value nameEq originalFinal last ->
  SortEarliestRoots nameEq keyEq trace ->
  CanonicalInputPlacement name key world error value nameEq keyEq originalFinal actors original trace
sortInputPlacement nameEq keyEq {originalFinal} {last} trace actors aligned empty unique same controls earliest =
  MkCanonicalInputPlacement same (sortCompleteRootPlacement nameEq keyEq trace aligned earliest)
    (\birth => fst (sortLocatedInsertSource nameEq keyEq trace aligned birth))
    (\birth, lifecycle => sortBirthBeforeLifecycle nameEq keyEq trace aligned empty unique birth lifecycle)
    (\child, parent, _, fiber, found, declaredParent =>
      case foreignControlLookupFound nameEq child (registry originalFinal) (registry last) fiber found
        (controlPointwise controls child) of
        MkForeignRelatedFiberFound reached reachedFound related =>
          sortChildPlacementAtBirth nameEq keyEq trace aligned empty unique
            (replace {p = \p => LocatedActionOccurrence (OInsert child p (fiberComponent reached)) trace}
              (trans (sym (sortRelatedFiberParent related)) declaredParent)
              (sortStaticBirthFromEmpty nameEq keyEq trace aligned empty child reached reachedFound)))

0 sortElemDecComplete :
  (itemEq : DecEq item) -> (wanted : item) -> (items : List item) ->
  Elem wanted items -> elemDec @{itemEq} wanted items = True
sortElemDecComplete itemEq wanted (head :: rest) member with (decEq @{itemEq} wanted head)
  sortElemDecComplete itemEq wanted (wanted :: rest) member | Yes Refl = Refl
  sortElemDecComplete itemEq wanted (wanted :: rest) Here | No different = void (different Refl)
  sortElemDecComplete itemEq wanted (head :: rest) (There later) | No different =
    sortElemDecComplete itemEq wanted rest later

0 sortAnyHit : (test : a -> Bool) -> (items : List a) -> (item : a) ->
  Elem item items -> test item = True -> any test items = True
sortAnyHit test items item present hit = visit items present
  where
    0 foundAlready : (xs : List a) -> foldl (\accepted, x => accepted || test x) True xs = True
    foundAlready [] = Refl
    foundAlready (_ :: xs) = foundAlready xs

    0 visit : (xs : List a) -> Elem item xs -> any test xs = True
    visit (_ :: rest) Here = rewrite hit in foundAlready rest
    visit (current :: rest) (There later) = branch (test current) Refl
      where
        0 branch : (observed : Bool) -> test current = observed -> any test (current :: rest) = True
        branch True exact = rewrite exact in foundAlready rest
        branch False exact = rewrite exact in visit rest later

||| A concrete obstruction not present in the endpoint support graph:
||| consecutive births cannot declare the same key, even when one of the
||| names will subsequently be retired and removed.
export
0 sortAdjacentBirthsDisjoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (shared : key) -> (left, right : name) -> (leftParent, rightParent : Parent name) ->
  (leftComponent, rightComponent : Component key value world error) ->
  Elem shared (dependencies (componentProvisions leftComponent)) ->
  Elem shared (dependencies (componentProvisions rightComponent)) ->
  (before, middle, after : SystemState name key value world error) ->
  (leftTag, rightTag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} (OInsert left leftParent leftComponent) before = Just (leftTag, middle) ->
  applyAction @{nameEq} @{keyEq} (OInsert right rightParent rightComponent) middle = Just (rightTag, after) -> Void
sortAdjacentBirthsDisjoint {value} {world} {error} nameEq keyEq shared left right leftParent rightParent
  leftComponent@(MkComponent deps provide program) rightComponent leftMember rightMember
  (MkSystemState ambient source) middle after leftTag rightTag leftRaw rightRaw =
  absurd
    (trans (sym (cong not overlap))
      (boolAndLeft (not (provisionOverlap @{keyEq} (componentProvisions rightComponent) provide))
        (provisionsDisjointFrom {value} {world} {error} @{keyEq} (componentProvisions rightComponent) (bindings source))
        (replace {p = \entries => provisionsDisjointFrom {value} {world} {error} @{keyEq}
          (componentProvisions rightComponent) entries = True}
          (insertObservedBindings (insertRuntimeObservation nameEq keyEq left leftParent leftComponent
            ambient source leftTag middle leftRaw))
          (snd (sortInsertSource nameEq keyEq right rightParent rightComponent middle after rightTag rightRaw)))))
  where
    0 overlap : provisionOverlap @{keyEq} (componentProvisions rightComponent) provide = True
    overlap = sortAnyHit (\k => elemDec @{keyEq} k (dependencies provide))
      (dependencies (componentProvisions rightComponent)) shared rightMember
      (sortElemDecComplete keyEq shared (dependencies provide) leftMember)

0 sortElemDecSound :
  (itemEq : DecEq item) -> (wanted : item) -> (items : List item) ->
  elemDec @{itemEq} wanted items = True -> Elem wanted items
sortElemDecSound itemEq wanted [] reached = absurd reached
sortElemDecSound itemEq wanted (current :: rest) reached with (decEq @{itemEq} wanted current)
  sortElemDecSound itemEq wanted (wanted :: rest) reached | Yes Refl = Here
  sortElemDecSound itemEq wanted (current :: rest) reached | No different =
    There (sortElemDecSound itemEq wanted rest reached)

||| The raw names born with a declaration of one fixed key (zero or one per
||| action). This observation is sensitive to withdrawn bindings in the past.
public export
sortSharedBirth : DecEq key -> key -> Action name key value world error -> List name
sortSharedBirth keyEq shared (OInsert actor parent component) =
  if elemDec @{keyEq} shared (dependencies (componentProvisions component)) then [actor] else []
sortSharedBirth keyEq shared (ORetire _) = []
sortSharedBirth keyEq shared (ORemove _) = []
sortSharedBirth keyEq shared (LBegin _) = []
sortSharedBirth keyEq shared (LAdvance _) = []
sortSharedBirth keyEq shared (LDivert _) = []
sortSharedBirth keyEq shared (LLeave _) = []
sortSharedBirth keyEq shared (LUnload _) = []

0 sortSharedBirthView :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (shared : key) -> (action : Action name key value world error) ->
  Either (sortSharedBirth keyEq shared action = [])
    (born : name ** parent : Parent name ** component : Component key value world error **
     (action = OInsert born parent component, Elem shared (dependencies (componentProvisions component))))
sortSharedBirthView keyEq shared (OInsert born parent component)
  with (elemDec @{keyEq} shared (dependencies (componentProvisions component))) proof declared
  sortSharedBirthView keyEq shared (OInsert born parent component) | False = Left Refl
  sortSharedBirthView keyEq shared (OInsert born parent component) | True =
    Right (born ** parent ** component ** (Refl, sortElemDecSound keyEq shared (dependencies (componentProvisions component)) declared))
sortSharedBirthView keyEq shared (ORetire _) = Left Refl
sortSharedBirthView keyEq shared (ORemove _) = Left Refl
sortSharedBirthView keyEq shared (LBegin _) = Left Refl
sortSharedBirthView keyEq shared (LAdvance _) = Left Refl
sortSharedBirthView keyEq shared (LDivert _) = Left Refl
sortSharedBirthView keyEq shared (LLeave _) = Left Refl
sortSharedBirthView keyEq shared (LUnload _) = Left Refl

export
0 sortAdjacentSharedBirthsCommute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (shared : key) ->
  (left, right : Action name key value world error) ->
  (before, middle, after : SystemState name key value world error) ->
  (leftTag, rightTag : RuleTag) ->
  applyAction @{nameEq} @{keyEq} left before = Just (leftTag, middle) ->
  applyAction @{nameEq} @{keyEq} right middle = Just (rightTag, after) ->
  sortSharedBirth keyEq shared left ++ sortSharedBirth keyEq shared right =
    sortSharedBirth keyEq shared right ++ sortSharedBirth keyEq shared left
sortAdjacentSharedBirthsCommute nameEq keyEq shared left right before middle after leftTag rightTag leftRaw rightRaw =
  case sortSharedBirthView keyEq shared left of
    Left empty => rewrite empty in sym (appendNilRightNeutral (sortSharedBirth keyEq shared right))
    Right (l ** lp ** lc ** (leftExact, leftMember)) => case sortSharedBirthView keyEq shared right of
      Left empty => rewrite empty in appendNilRightNeutral (sortSharedBirth keyEq shared left)
      Right (r ** rp ** rc ** (rightExact, rightMember)) =>
        void (sortAdjacentBirthsDisjoint nameEq keyEq shared l r lp rp lc rc leftMember rightMember
          before middle after leftTag rightTag
          (replace {p = \act => applyAction @{nameEq} @{keyEq} act before = Just (leftTag, middle)} leftExact leftRaw)
          (replace {p = \act => applyAction @{nameEq} @{keyEq} act middle = Just (rightTag, after)} rightExact rightRaw))
