module DGamma.CP5ReachedProjectionEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP4SupportQuiescence
import DGamma.CP5L3R46LookupAtMember
import DGamma.CP5L3R46MemberAtLookup
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47ProviderOfInstalled
import DGamma.CP5L3R47SelectedInstalled
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5ReachedEmptyRows
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionRows
import DGamma.CP5ReachedProjectionRules
import DGamma.CP5ReachedProjectionTape
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 activeInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (row : Fiber name key value world error) -> isActive (fiberLifecycle row) = True -> installed (fiberLifecycle row) = True
activeInstalled (MkFiber _ _ _ _ (Active _ _)) _ = Refl
activeInstalled (MkFiber _ _ _ _ (Inactive _)) Refl impossible
activeInstalled (MkFiber _ _ _ _ (Reloading _ _ _)) Refl impossible
activeInstalled (MkFiber _ _ _ _ (Unloading _ _ _)) Refl impossible

0 idleNotActive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (row : Fiber name key value world error) -> isActive (fiberLifecycle (idleProjection row)) = False
idleNotActive (MkFiber _ _ _ _ _) = Refl

0 presentActiveForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  {observed : Maybe (Fiber name key value world error)} -> (cell : Fiber name key value world error) ->
  ProjectedRow withdrawn actor kept (Just cell) observed ->
  Not (Elem actor withdrawn) -> kept ->
  (peer : Fiber name key value world error ** (observed = Just peer, RuntimeRowImage cell peer))
presentActiveForward cell (Withdrawn drops) outside _ = void (outside drops)
presentActiveForward cell (ProjectedIdle _ notKept) _ kept = void (notKept kept)
presentActiveForward cell (ProjectedLive {other} _ _ image) _ _ = (other ** (Refl, image))

0 presentActiveBackward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  {observed : Maybe (Fiber name key value world error)} -> (cell : Fiber name key value world error) ->
  ProjectedRow withdrawn actor kept observed (Just cell) -> isActive (fiberLifecycle cell) = True ->
  (peer : Fiber name key value world error ** (observed = Just peer, RuntimeRowImage peer cell))
presentActiveBackward _ (ProjectedIdle {row} _ _) active = void (uninhabited (trans (sym (idleNotActive row)) active))
presentActiveBackward _ (ProjectedLive {row} _ _ image) _ = (row ** (Refl, image))

0 lookupBindingRows :
  {key : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (wanted : key) -> (l, r : CoeffectContext key value) ->
  bindings l = bindings r -> lookupBinding @{ke} wanted l = lookupBinding @{ke} wanted r
lookupBindingRows ke wanted (MkCoeffectContext entries _) (MkCoeffectContext others _) rows = cong (lookupEntries @{ke} wanted) rows

||| Runtime projection at the final cut preserves the actual resolver, in
||| both directions: the same retained Active providers witness each hit.
export
0 projectedFinalProviders :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  (original, projected : SystemState name key value world error) ->
  CutProjection ne ke withdrawn (NoTransitions {state = original}) projected ->
  ((a : name) -> supportedActiveAt @{ne} a original = True -> Not (Elem a withdrawn)) ->
  registryWellFormed @{ne} @{ke} original = True -> registryWellFormed @{ne} @{ke} projected = True ->
  (wanted : key) -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry original) =
    providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected)
projectedFinalProviders {name} {key} {world} {error} {value} ne ke {withdrawn} original projected frame outside validOrig validProj wanted =
  compare (providerOf @{ne} @{ke} {value} {world} {error} wanted (registry original)) Refl
  where
    0 toProjected : (actor : name) -> ProviderOfSound name key world error value ne ke wanted actor (registry original) ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just actor
    toProjected actor sound = case presentActiveForward (providerOfFiber sound)
      (projectedByLookups (providerOfLookup sound) Refl (frame actor))
      (outside actor (activeFlag actor sound))
      (MkFinalEpisodeAt (InstalledEnd (trans (installedAtFound ne actor original (providerOfFiber sound) (providerOfLookup sound))
        (activeInstalled (providerOfFiber sound) (providerOfActive sound)))) (activeFlag actor sound)) of
          (peer ** (found, match)) => identify actor (providerOfFiber sound) peer (providerOfActive sound) (l3r47SelectedInstalled sound) found match
      where
        0 activeFlag : (actor : name) -> ProviderOfSound name key world error value ne ke wanted actor (registry original) ->
          supportedActiveAt @{ne} actor original = True
        activeFlag actor sound = trans (l3r47ActiveAtLookup ne original actor (providerOfFiber sound) (providerOfLookup sound)) (providerOfActive sound)

        0 identify : (actor : name) -> (old, peer : Fiber name key value world error) -> isActive (fiberLifecycle old) = True ->
          memberKey @{ke} wanted (ownedValues (fiberTable old)) = True -> lookupFiber @{ne} actor (registry projected) = Just peer ->
          RuntimeRowImage old peer -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just actor
        identify actor _ _ active installed found (SameRuntimeRow {component} {parent} {bit} {life} {l} {r} rows) =
          l3r47ProviderOfInstalled ne ke wanted (registry projected) (registryWellFormedPairwiseOpenAnchor ne ke projected validProj)
            actor (MkFiber component parent bit r life) found active (trans (sym (cong isJust (lookupBindingRows ke wanted (ownedValues l) (ownedValues r) rows))) installed)

    0 toOriginal : (actor : name) -> ProviderOfSound name key world error value ne ke wanted actor (registry projected) ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted (registry original) = Just actor
    toOriginal actor sound = case presentActiveBackward (providerOfFiber sound)
      (projectedByLookups Refl (providerOfLookup sound) (frame actor)) (providerOfActive sound) of
        (old ** (found, match)) => identify actor old (providerOfFiber sound) (providerOfActive sound) (l3r47SelectedInstalled sound) found match
      where
        0 identify : (actor : name) -> (old, peer : Fiber name key value world error) -> isActive (fiberLifecycle peer) = True ->
          memberKey @{ke} wanted (ownedValues (fiberTable peer)) = True -> lookupFiber @{ne} actor (registry original) = Just old ->
          RuntimeRowImage old peer -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry original) = Just actor
        identify actor _ _ active installed found (SameRuntimeRow {component} {parent} {bit} {life} {l} {r} rows) =
          l3r47ProviderOfInstalled ne ke wanted (registry original) (registryWellFormedPairwiseOpenAnchor ne ke original validOrig)
            actor (MkFiber component parent bit l life) found active (trans (cong isJust (lookupBindingRows ke wanted (ownedValues l) (ownedValues r) rows)) installed)

    0 compare : (old : Maybe name) -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry original) = old ->
      old = providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected)
    compare (Just actor) found = sym (toProjected actor (providerOfSound ne ke wanted actor (registry original) found))
    compare Nothing missing = none (providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected)) Refl
      where
        0 none : (seen : Maybe name) -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = seen -> Nothing = seen
        none Nothing _ = Refl
        none (Just actor) found = void (nothingIsNotJust (trans (sym missing)
          (toOriginal actor (providerOfSound ne ke wanted actor (registry projected) found))))

0 projectedResolve :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (l, r : Registry name key value world error) ->
  ((wanted : key) -> providerOf @{ne} @{ke} {value} {world} {error} wanted l = providerOf @{ne} @{ke} {value} {world} {error} wanted r) ->
  (deps : List key) -> resolveView @{ne} @{ke} {value} {world} {error} deps l = resolveView @{ne} @{ke} {value} {world} {error} deps r
projectedResolve ne ke l r same [] = Refl
projectedResolve {name} {key} {world} {error} {value} ne ke l r same (k :: ks) =
  observe (providerOf @{ne} @{ke} {value} {world} {error} k r) Refl
  where
    0 observe : (seen : Maybe name) -> providerOf @{ne} @{ke} {value} {world} {error} k r = seen ->
      resolveView @{ne} @{ke} {value} {world} {error} (k :: ks) l = resolveView @{ne} @{ke} {value} {world} {error} (k :: ks) r
    observe Nothing found = rewrite trans (same k) found in rewrite found in Refl
    observe (Just provider) found = rewrite trans (same k) found in rewrite found in
      cong (map (ProviderView provider)) (projectedResolve ne ke l r same ks)

0 quietImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (l, r : Registry name key value world error) ->
  ((deps : List key) -> resolveView @{ne} @{ke} {value} {world} {error} deps l = resolveView @{ne} @{ke} {value} {world} {error} deps r) ->
  {old, next : Fiber name key value world error} -> RuntimeRowImage old next ->
  quietFiber @{ne} @{ke} old l = quietFiber @{ne} @{ke} next r
quietImage {name} {key} {world} {error} {value} ne ke l r resolve (SameRuntimeRow {component} {parent} {life} {bit} {l = tL} {r = tR} rows) =
  inspect bit life
  where
    0 inspect : (retired : Bool) -> (phase : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
      quietFiber @{ne} @{ke} (MkFiber component parent retired tL phase) l = quietFiber @{ne} @{ke} (MkFiber component parent retired tR phase) r
    inspect False (Active undo view) = cong (\target => targetMatches @{ne} target view) (resolve _)
    inspect True (Active undo view) = Refl
    inspect False (Inactive Nothing) = cong isNothing (resolve (dependencies (componentDependencies component)))
    inspect True (Inactive Nothing) = Refl
    inspect _ (Inactive (Just _)) = Refl
    inspect _ (Reloading _ _ _) = Refl
    inspect _ (Unloading _ _ _) = Refl

0 allRecursiveByMember : {a : Type} -> (test : a -> Bool) -> (xs : List a) ->
  ((x : a) -> Elem x xs -> test x = True) -> allRecursive test xs = True
allRecursiveByMember test [] each = Refl
allRecursiveByMember test (x :: xs) each = rewrite each x Here in allRecursiveByMember test xs (\y, there => each y (There there))

0 allListByMember : {a : Type} -> (test : a -> Bool) -> (xs : List a) ->
  ((x : a) -> Elem x xs -> test x = True) -> allList test xs = True
allListByMember test [] each = Refl
allListByMember test (x :: xs) each = rewrite each x Here in allListByMember test xs (\y, there => each y (There there))

0 allListAtMember : {a : Type} -> (test : a -> Bool) -> (xs : List a) -> {x : a} ->
  allList test xs = True -> Elem x xs -> test x = True
allListAtMember test (x :: xs) yes Here = boolAndLeft _ _ yes
allListAtMember test (y :: ys) yes (There later) = allListAtMember test ys (boolAndRight _ _ yes) later

0 noFailedAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (source : SystemState name key value world error) -> noFailedFibers source = True ->
  (actor : name) -> (row : Fiber name key value world error) -> lookupFiber @{ne} actor (registry source) = Just row -> fiberNotFailed row = True
noFailedAt ne source healthy actor row found = allListAtMember notFailedEntry (registryFibers (registry source)) healthy
  (l3r46MemberAtLookup ne (registry source) actor row found)

||| At the quiet healthy end the dormant projection is exact on live data
||| too: a non-Active original is Inactive Nothing with an empty own table.
export
0 projectedFinalPresentImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  (original, projected : SystemState name key value world error) ->
  CutProjection ne ke withdrawn (NoTransitions {state = original}) projected ->
  quiet @{ne} @{ke} original = True -> noFailedFibers original = True -> EmptyIdleSeeds ne original ->
  (actor : name) -> (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry projected) = Just cell ->
  (old : Fiber name key value world error ** (lookupFiber @{ne} actor (registry original) = Just old, RuntimeRowImage old cell))
projectedFinalPresentImage {name} {key} {world} {error} {value} ne ke {withdrawn} original projected frame quietEnd healthy seed actor cell fresh =
  see (lookupFiber @{ne} actor (registry original)) Refl cell
    (projectedByLookups Refl fresh (frame actor))
  where
    0 result : Fiber name key value world error -> Type
    result candidate = (old : Fiber name key value world error **
      (lookupFiber @{ne} actor (registry original) = Just old, RuntimeRowImage old candidate))

    0 inactiveRow : (old : Fiber name key value world error) -> lookupFiber @{ne} actor (registry original) = Just old ->
      Not (FinalEpisodeAt ne ke actor (NoTransitions {state = original})) -> RuntimeRowImage old (idleProjection old)
    inactiveRow old@(MkFiber _ _ _ _ (Inactive Nothing)) found _ =
      SameRuntimeRow (seed actor old found (installedAtFound ne actor original old found))
    inactiveRow old@(MkFiber _ _ _ _ (Inactive (Just _))) found _ = void (uninhabited (noFailedAt ne original healthy actor old found))
    inactiveRow old@(MkFiber _ _ _ _ (Reloading _ _ _)) found _ = void (uninhabited (quietFiberFromState ne ke original quietEnd actor old found))
    inactiveRow old@(MkFiber _ _ _ _ (Unloading _ _ _)) found _ = void (uninhabited (quietFiberFromState ne ke original quietEnd actor old found))
    inactiveRow old@(MkFiber _ _ _ _ (Active _ _)) found notKept = void (notKept
      (MkFinalEpisodeAt (InstalledEnd (installedAtFound ne actor original old found)) (l3r47ActiveAtLookup ne original actor old found)))

    0 see : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry original) = seen ->
      (candidate : Fiber name key value world error) ->
      ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor (NoTransitions {state = original})) seen (Just candidate) -> result candidate
    see _ found _ (ProjectedIdle {row} _ notKept) = (row ** (found, inactiveRow row found notKept))
    see _ found _ (ProjectedLive {row} _ _ image) = (row ** (found, image))

0 sameHealthy :
  {name, key, world, error : Type} -> {value : key -> Type} -> {l, r : Fiber name key value world error} ->
  RuntimeRowImage l r -> fiberNotFailed l = fiberNotFailed r
sameHealthy {name} {key} {world} {error} {value} (SameRuntimeRow {component} {parent} {bit} {l} {r} {life} _) = see life
  where
    0 see : (phase : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
      fiberNotFailed (MkFiber component parent bit l phase) = fiberNotFailed (MkFiber component parent bit r phase)
    see (Inactive Nothing) = Refl
    see (Inactive (Just _)) = Refl
    see (Reloading _ _ _) = Refl
    see (Active _ _) = Refl
    see (Unloading _ _ _) = Refl

||| Native health and quiet are preserved on the actual projected end;
||| neither is a Boolean equality about a caller-provided replay.
export
0 projectedFinalQuietHealthy :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  (original, projected : SystemState name key value world error) ->
  CutProjection ne ke withdrawn (NoTransitions {state = original}) projected ->
  ((a : name) -> supportedActiveAt @{ne} a original = True -> Not (Elem a withdrawn)) ->
  registryWellFormed @{ne} @{ke} original = True -> registryWellFormed @{ne} @{ke} projected = True ->
  quiet @{ne} @{ke} original = True -> noFailedFibers original = True -> EmptyIdleSeeds ne original ->
  (quiet @{ne} @{ke} projected = True, noFailedFibers projected = True)
projectedFinalQuietHealthy {name} {key} {world} {error} {value} ne ke {withdrawn} original projected frame outside validOrig validProj quietEnd healthy seed =
  (allRecursiveByMember (quietEntryFor @{ne} @{ke} (registry projected)) (registryFibers {name} {key} {world} {error} {value} (registry projected)) (\entry, member => fst (observe entry member)),
   allListByMember notFailedEntry (registryFibers {name} {key} {world} {error} {value} (registry projected)) (\entry, member => snd (observe entry member)))
  where
    0 observe : (entry : Binding name (FiberAt name key value world error)) -> Elem entry (registryFibers {name} {key} {world} {error} {value} (registry projected)) ->
      (quietEntryFor @{ne} @{ke} {name} {key} {world} {error} {value} (registry projected) entry = True, notFailedEntry {name} {key} {world} {error} {value} entry = True)
    observe (Bind actor cell) member =
      case projectedFinalPresentImage ne ke original projected frame quietEnd healthy seed actor cell
        (l3r46LookupAtMember ne (registry projected) actor cell member) of
          (old ** (oldFound, same)) =>
            ( trans (sym (quietImage ne ke (registry original) (registry projected)
                (projectedResolve ne ke (registry original) (registry projected)
                  (projectedFinalProviders ne ke original projected frame outside validOrig validProj)) same))
                (quietFiberFromState ne ke original quietEnd actor old oldFound),
              trans (sym (sameHealthy same)) (noFailedAt ne original healthy actor old oldFound))

export
0 reachedOriginalFinalSeeds :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  ReachedTapeData ne ke protocol original -> EmptyIdleSeeds ne final
reachedOriginalFinalSeeds {ne} {ke} {final} {original} physical actor cell found stopped =
  trans (sym (cong bindings (projectedActorTable ne actor final cell found)))
    (reachedInactiveEntriesFromEmpty ne ke actor original (reachedEmpty0 physical) (reachedAligned physical) (reachedSilent physical) stopped)

export
0 reachedProjectionHealth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} -> {withdrawn : List name} ->
  ReachedTapeData ne ke protocol original ->
  ((a : name) -> supportedActiveAt @{ne} a final = True -> Not (Elem a withdrawn)) ->
  (seed : ReachedProjectionTape ne ke protocol withdrawn Z original initial) ->
  (quiet @{ne} @{ke} (projectedEnd seed) = True, noFailedFibers (projectedEnd seed) = True)
reachedProjectionHealth {ne} {ke} {final} {original} physical outside seed =
  projectedFinalQuietHealthy ne ke final (projectedEnd seed) (projectedFinalFrame seed) outside
    (alignedTraceWellFormedEnd ne ke original (reachedAligned physical) (reachedValid0 physical))
    (alignedTraceWellFormedEnd ne ke (projectedTape seed) (wordAligned (projectedWord seed)) (reachedValid0 physical))
    (reachedQuiet physical) (reachedHealthy physical) (reachedOriginalFinalSeeds physical)
