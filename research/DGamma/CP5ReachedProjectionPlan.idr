module DGamma.CP5ReachedProjectionPlan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47ProviderOfInstalled
import DGamma.CP5L3R48NoUnloadingSuffix
import DGamma.CP5L3R52QuietStableActive
import DGamma.CP5L3R52ResolveSuccessfulEntries
import DGamma.CP5L3R52ViewLookupAt
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R53OwnedProviderRead
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import Data.Maybe
import Data.List
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership in the final, continuously installed episode, as seen at an
||| actual source cut. A temporary Active row does not qualify.
public export
record FinalEpisodeAt
  {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (actor : name)
  {first, final : SystemState name key value world error}
  (suffix : Transitions first final) where
  constructor MkFinalEpisodeAt
  0 finalEpisodeInstalled : InstalledTrace name key world error value ne ke actor suffix
  0 finalEpisodeActive : supportedActiveAt @{ne} actor final = True

export
0 decideFinalEpisodeAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {first, final : SystemState name key value world error} -> {suffix : Transitions first final} ->
  AlignedTransitions name key world error value ne ke suffix -> Dec (FinalEpisodeAt ne ke actor suffix)
decideFinalEpisodeAt ne ke actor {final} AlignedEnd =
  case decEq (supportedActiveAt @{ne} actor final) True of
    No notActive => No (notActive . finalEpisodeActive)
    Yes active => case decEq (installedAt @{ne} actor final) True of
      Yes installed => Yes (MkFinalEpisodeAt (InstalledEnd installed) active)
      No notInstalled => No (\(MkFinalEpisodeAt (InstalledEnd installed) _) => notInstalled installed)
decideFinalEpisodeAt {name} {key} {world} {error} {value} ne ke actor
    (AlignedStep {first} action tag checked rest aligned) =
  case decideFinalEpisodeAt ne ke actor aligned of
    No laterNo => No (\(MkFinalEpisodeAt (InstalledStep _ _ _ _ _ later) active) => laterNo (MkFinalEpisodeAt later active))
    Yes (MkFinalEpisodeAt later active) => case decEq (installedAt @{ne} actor first) True of
      No noSource => No (\(MkFinalEpisodeAt (InstalledStep _ _ _ _ installed _) _) => noSource installed)
      Yes installed => Yes (MkFinalEpisodeAt (InstalledStep action tag checked rest installed later) active)

||| A stable value at the start of a retained episode must come from an
||| Active provider: Unloading cannot return to Active without an Unload.
export
0 finalEpisodeStableActive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {suffix : Transitions first final} ->
  FinalEpisodeAt ne ke actor suffix ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry first) = Just cell ->
  stableProvider (fiberLifecycle cell) = True -> isActive (fiberLifecycle cell) = True
finalEpisodeStableActive _ (MkFiber _ _ _ _ (Active _ _)) _ _ = Refl
finalEpisodeStableActive _ (MkFiber _ _ _ _ (Inactive _)) _ Refl impossible
finalEpisodeStableActive _ (MkFiber _ _ _ _ (Reloading _ _ _)) _ Refl impossible
finalEpisodeStableActive {ne} {ke} {actor} {final} kept (MkFiber _ _ _ _ (Unloading _ _ _)) found _ =
  case l3r65ReadActiveRow ne final actor (finalEpisodeActive kept) of
    MkL3R65ActiveRow component parent bit table undo view atEnd =>
      void (l3r48NoUnloadingSuffix ne ke actor (finalEpisodeInstalled kept)
        (MkFiber component parent bit table (Active undo view)) atEnd Refl (rewrite found in Refl))

||| The state relation used when replaying a retained native cursor. It is
||| only a statement about lookups at this reached cut, not about effects at
||| transformed inputs or all iterator origins.
public export
0 ExactFinalRows :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {first, final : SystemState name key value world error} ->
  Transitions first final -> SystemState name key value world error -> Type
ExactFinalRows ne ke {first} suffix projected =
  (actor : name) -> FinalEpisodeAt ne ke actor suffix ->
    lookupFiber @{ne} actor (registry projected) = lookupFiber @{ne} actor (registry first)

||| The old and projected views resolve against the exact same provider
||| row. Read both the target scan and the dependent provider value.
export
0 projectedProviderRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {provider : name} -> {wanted : key} -> {provided : value wanted} ->
  {first, final, projected : SystemState name key value world error} -> {suffix : Transitions first final} ->
  registryWellFormed @{ne} @{ke} projected = True ->
  ExactFinalRows ne ke suffix projected ->
  FinalEpisodeAt ne ke provider suffix ->
  StableProviderValue name key world error value ne ke provider wanted provided first ->
  ( providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just provider,
    providerValueAt @{ne} @{ke} provider wanted projected = Just provided )
projectedProviderRead {ne} {ke} {provider} {wanted} {projected} valid frame kept snapshot =
  (l3r47ProviderOfInstalled ne ke wanted (registry projected)
      (registryWellFormedPairwiseOpenAnchor ne ke projected valid) provider (stableValueFiber snapshot)
      targetFound (finalEpisodeStableActive kept (stableValueFiber snapshot) (stableValueFound snapshot)
        (stableValueLifecycle snapshot)) (cong isJust sourceOwned),
    trans (l3r53OwnedProviderRead ne ke provider wanted projected (stableValueFiber snapshot) targetFound) sourceOwned)
  where
    0 targetFound : lookupFiber @{ne} provider (registry projected) = Just (stableValueFiber snapshot)
    targetFound = trans (frame provider kept) (stableValueFound snapshot)

    0 sourceOwned : lookupBinding @{ke} wanted (ownedValues (fiberTable (stableValueFiber snapshot))) = Just provided
    sourceOwned = trans (sym (l3r53OwnedProviderRead ne ke provider wanted first (stableValueFiber snapshot) (stableValueFound snapshot)))
      (stableValuePresent snapshot)

0 resolveProjectedProviders :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (deps : List key) ->
  (fibers : Registry name key value world error) -> (view : View name deps) ->
  ((wanted : key) -> (position : Elem wanted deps) ->
    providerOf @{ne} @{ke} {value} {world} {error} wanted fibers = Just (l3r52ViewProviderAt view position)) ->
  resolveView @{ne} @{ke} {value} {world} {error} deps fibers = Just view
resolveProjectedProviders ne ke [] fibers EmptyView reads = Refl
resolveProjectedProviders {name} {value} {world} {error} ne ke (key :: deps) fibers (ProviderView provider tail) reads =
  rewrite reads key Here in
  rewrite resolveProjectedProviders {name} {value} {world} {error} ne ke deps fibers tail (\wanted, later => reads wanted (There later)) in Refl

||| Recheck a retained Advance's entire committed capability and target.
||| Every dependency is justified by its actual continuously installed
||| provider along the native suffix to the quiet endpoint.
export
0 reachedCommittedProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {first, final, projected : SystemState name key value world error} ->
  (suffix : Transitions first final) ->
  AlignedTransitions name key world error value ne ke suffix -> FinalEpisodeAt ne ke actor suffix ->
  registryWellFormed @{ne} @{ke} first = True -> registryWellFormed @{ne} @{ke} projected = True ->
  quiet @{ne} @{ke} final = True -> ExactFinalRows ne ke suffix projected ->
  (providers : List name) -> (snap : CommittedSnapshot name key world error value ne actor providers first) ->
  ( resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (fiberComponent (committedFiber snap))))
      (registry projected) = Just (committedView snap),
    resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (fiberComponent (committedFiber snap))))
      (committedView snap) (registry projected) =
    resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (fiberComponent (committedFiber snap))))
      (committedView snap) (registry first) )
reachedCommittedProjection {name} {key} {value} {world} {error} ne ke actor {first} {final} {projected}
    suffix aligned kept valid validProjected quietEnd frame providers snap =
  ( resolveProjectedProviders {name} {key} {value} {world} {error} ne ke deps (registry projected) (committedView snap)
      (\wanted, position => case readEntry wanted position of (_ ** (_, scan, _)) => scan),
    case l3r52ResolveSuccessfulEntries ne ke deps first projected (committedView snap) (committedView snap)
      (\wanted, position => case readEntry wanted position of (provided ** (source, _, target)) => (provided ** (source, target))) of
        (_ ** (source, target)) => trans target (sym source) )
  where
    0 deps : List key
    deps = dependencies (componentDependencies (fiberComponent (committedFiber snap)))

    0 atSource : {wanted : key} -> {provider : name} -> {finish : SystemState name key value world error} ->
      {tape : Transitions first finish} ->
      ConsumerResolutionConstant name key world error value ne ke actor wanted provider tape ->
      resolvedProviderAt @{ne} @{ke} actor wanted provider first = True
    atSource (ResolutionConstantEnd hit) = hit
    atSource (ResolutionConstantStep _ _ hit _) = hit

    0 readChosen : (wanted : key) -> (choice : name) ->
      viewLookup @{ke} wanted deps (committedView snap) = Just choice ->
      (provided : value wanted **
        ( providerValueAt @{ne} @{ke} choice wanted first = Just provided,
          providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just choice,
          providerValueAt @{ne} @{ke} choice wanted projected = Just provided ))
    readChosen wanted choice picked =
      readResolution wanted choice (resolvedConstantInstalledTrace ne ke actor wanted choice providers suffix
        (finalEpisodeInstalled kept) snap picked)
      where
        0 readResolution : (k : key) -> (provider : name) ->
          ConsumerResolutionConstant name key world error value ne ke actor k provider suffix ->
          (provided : value k **
            ( providerValueAt @{ne} @{ke} provider k first = Just provided,
              providerOf @{ne} @{ke} {value} {world} {error} k (registry projected) = Just provider,
              providerValueAt @{ne} @{ke} provider k projected = Just provided ))
        readResolution k provider resolution =
          case resolvedProviderData ne ke actor k provider first valid (atSource resolution) of
            MkResolvedProviderData cell found stable provided present _ =>
              checkProvider provider k provided (MkStableProviderValue cell found stable present)
                (providerValueConstantTrace ne ke actor provider k provided suffix aligned valid resolution
                  (MkStableProviderValue cell found stable present))
          where
            0 checkProvider : (n : name) -> (wanted : key) -> (provided : value wanted) ->
              StableProviderValue name key world error value ne ke n wanted provided first ->
              ProviderValueTraceResult name key world error value ne ke n wanted provided suffix ->
              (result : value wanted **
                ( providerValueAt @{ne} @{ke} n wanted first = Just result,
                  providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just n,
                  providerValueAt @{ne} @{ke} n wanted projected = Just result ))
            checkProvider n wanted provided source (MkProviderValueTraceResult _ atEnd _ installed) =
              case projectedProviderRead validProjected frame (MkFinalEpisodeAt installed
                (trans (l3r47ActiveAtLookup ne final n (stableValueFiber atEnd) (stableValueFound atEnd))
                  (l3r52QuietStableActive ne ke final quietEnd n (stableValueFiber atEnd) (stableValueFound atEnd) (stableValueLifecycle atEnd)))) source of
                  (scan, same) => (provided ** (stableValuePresent source, scan, same))

    0 readEntry : (wanted : key) -> (position : Elem wanted deps) ->
      (provided : value wanted **
        ( providerValueAt @{ne} @{ke} (l3r52ViewProviderAt (committedView snap) position) wanted first = Just provided,
          providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) =
            Just (l3r52ViewProviderAt (committedView snap) position),
          providerValueAt @{ne} @{ke} (l3r52ViewProviderAt (committedView snap) position) wanted projected = Just provided ))
    readEntry wanted position = readChosen wanted (l3r52ViewProviderAt (committedView snap) position)
      (l3r52ViewLookupAt ke (committedView snap) (uniqueDependencies (componentDependencies (fiberComponent (committedFiber snap)))) position)
