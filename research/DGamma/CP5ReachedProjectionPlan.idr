module DGamma.CP5ReachedProjectionPlan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47ProviderOfInstalled
import DGamma.CP5L3R48NoUnloadingSuffix
import DGamma.CP5L3R48CheckedForeignLookup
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

||| Exact run-time data, ignoring only the certificates erased inside
||| OwnedTable. The program cursor, accumulator and view stay literal.
public export
data RuntimeRowImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Fiber name key value world error -> Fiber name key value world error -> Type where
  SameRuntimeRow :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
    {l, r : OwnedTable key value (componentProvisions component)} ->
    {life : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)} ->
    (0 rows : bindings (ownedValues l) = bindings (ownedValues r)) ->
    RuntimeRowImage (MkFiber component parent bit l life) (MkFiber component parent bit r life)

public export
data RuntimeLookupImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (Fiber name key value world error) -> Maybe (Fiber name key value world error) -> Type where
  SameMissing : {name, key, world, error : Type} -> {value : key -> Type} -> RuntimeLookupImage {name} {key} {world} {error} {value} Nothing Nothing
  SamePresent : {name, key, world, error : Type} -> {value : key -> Type} ->
    {l, r : Fiber name key value world error} -> RuntimeRowImage l r -> RuntimeLookupImage (Just l) (Just r)

||| The state relation used when replaying a retained native cursor. It is
||| only a statement about lookups at this reached cut, not about effects at
||| transformed inputs or all iterator origins.
public export
0 FinalRowImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {first, final : SystemState name key value world error} ->
  Transitions first final -> SystemState name key value world error -> Type
FinalRowImage {name} {key} {world} {error} {value} ne ke {first} suffix projected =
  (actor : name) -> FinalEpisodeAt ne ke actor suffix ->
    RuntimeLookupImage {name} {key} {world} {error} {value}
      (lookupFiber @{ne} actor (registry first)) (lookupFiber @{ne} actor (registry projected))

||| The old and projected views resolve against the exact same provider
||| row. Read both the target scan and the dependent provider value.
export
0 projectedProviderRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {provider : name} -> {wanted : key} -> {provided : value wanted} ->
  {first, final, projected : SystemState name key value world error} -> {suffix : Transitions first final} ->
  registryWellFormed @{ne} @{ke} projected = True ->
  FinalRowImage ne ke suffix projected ->
  FinalEpisodeAt ne ke provider suffix ->
  StableProviderValue name key world error value ne ke provider wanted provided first ->
  ( providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just provider,
    providerValueAt @{ne} @{ke} provider wanted projected = Just provided )
projectedProviderRead {name} {key} {world} {error} {value} {ne} {ke} {provider} {wanted} {projected} valid frame kept snapshot =
  readImage (stableValueFiber snapshot) (stableValueFound snapshot)
    (replace {p = \cell => RuntimeLookupImage cell (lookupFiber {name} {key} {world} {error} {value} @{ne} provider (registry projected))}
      (stableValueFound snapshot) (frame provider kept))
  where
    0 valueLookup : (l, r : CoeffectContext key value) -> bindings l = bindings r ->
      lookupBinding @{ke} wanted l = lookupBinding @{ke} wanted r
    valueLookup (MkCoeffectContext entries _) (MkCoeffectContext others _) rows = cong (lookupEntries @{ke} wanted) rows

    0 readImage : (source : Fiber name key value world error) -> lookupFiber @{ne} provider (registry first) = Just source ->
      RuntimeLookupImage (Just source) (lookupFiber {name} {key} {world} {error} {value} @{ne} provider (registry projected)) ->
      ( providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just provider,
        providerValueAt @{ne} @{ke} provider wanted projected = Just provided )
    readImage source srcFound image =
      readPresent source srcFound (lookupFiber @{ne} provider (registry projected)) Refl image
      where
        0 readPresent : (source : Fiber name key value world error) -> lookupFiber @{ne} provider (registry first) = Just source ->
          (observed : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} provider (registry projected) = observed ->
          RuntimeLookupImage (Just source) observed ->
          ( providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just provider,
            providerValueAt @{ne} @{ke} provider wanted projected = Just provided )
        readPresent _ sourceFound _ projectedFound (SamePresent (SameRuntimeRow {component} {parent} {bit} {l} {r = table} {life} rows)) =
          report (MkFiber component parent bit table life) projectedFound (trans (sym (valueLookup (ownedValues l) (ownedValues table) rows))
            (trans (sym (l3r53OwnedProviderRead ne ke provider wanted first _ sourceFound)) (stableValuePresent snapshot))) active
          where
            0 active : isActive life = True
            active = finalEpisodeStableActive kept (MkFiber component parent bit l life) sourceFound
              (replace {p = \row => stableProvider (fiberLifecycle row) = True}
                (justInjective (trans (sym (stableValueFound snapshot)) sourceFound)) (stableValueLifecycle snapshot))

            0 report : (cell : Fiber name key value world error) -> lookupFiber @{ne} provider (registry projected) = Just cell ->
              lookupBinding @{ke} wanted (ownedValues (fiberTable cell)) = Just provided -> isActive (fiberLifecycle cell) = True ->
              ( providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just provider,
                providerValueAt @{ne} @{ke} provider wanted projected = Just provided )
            report cell found hit enabled =
              (l3r47ProviderOfInstalled ne ke wanted (registry projected)
                (registryWellFormedPairwiseOpenAnchor ne ke projected valid) provider cell found enabled (cong isJust hit),
               trans (l3r53OwnedProviderRead ne ke provider wanted projected cell found) hit)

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

0 resolutionAtFirst :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, provider : name} -> {wanted : key} ->
  {first, final : SystemState name key value world error} -> {suffix : Transitions first final} ->
  ConsumerResolutionConstant name key world error value ne ke actor wanted provider suffix ->
  resolvedProviderAt @{ne} @{ke} actor wanted provider first = True
resolutionAtFirst (ResolutionConstantEnd hit) = hit
resolutionAtFirst (ResolutionConstantStep _ _ hit _) = hit

||| Given one actual committed key at an installed cursor, recover the
||| provider's source lookup and final-episode membership together.
export
0 committedFinalProvider :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {first, final : SystemState name key value world error} -> (suffix : Transitions first final) ->
  AlignedTransitions name key world error value ne ke suffix -> FinalEpisodeAt ne ke actor suffix ->
  registryWellFormed @{ne} @{ke} first = True -> quiet @{ne} @{ke} final = True ->
  (providers : List name) -> (snap : CommittedSnapshot name key world error value ne actor providers first) ->
  (wanted : key) -> (provider : name) ->
  viewLookup @{ke} wanted (dependencies (componentDependencies (fiberComponent (committedFiber snap)))) (committedView snap) = Just provider ->
  (provided : value wanted **
    (FinalEpisodeAt ne ke provider suffix, StableProviderValue name key world error value ne ke provider wanted provided first))
committedFinalProvider {name} {key} {world} {error} {value} ne ke actor {first} {final} suffix aligned kept valid quietEnd providers snap wanted provider chosen =
  readResolution (resolvedConstantInstalledTrace ne ke actor wanted provider providers suffix (finalEpisodeInstalled kept) snap chosen)
  where
    0 result : Type
    result = (provided : value wanted **
      (FinalEpisodeAt ne ke provider suffix, StableProviderValue name key world error value ne ke provider wanted provided first))

    0 certify : (provided : value wanted) -> StableProviderValue name key world error value ne ke provider wanted provided first ->
      ProviderValueTraceResult name key world error value ne ke provider wanted provided suffix -> result
    certify provided source (MkProviderValueTraceResult _ atEnd _ installed) =
      (provided ** (MkFinalEpisodeAt installed
        (trans (l3r47ActiveAtLookup ne final provider (stableValueFiber atEnd) (stableValueFound atEnd))
          (l3r52QuietStableActive ne ke final quietEnd provider (stableValueFiber atEnd) (stableValueFound atEnd) (stableValueLifecycle atEnd))),
        source))

    0 readResolution : ConsumerResolutionConstant name key world error value ne ke actor wanted provider suffix -> result
    readResolution resolution = case resolvedProviderData ne ke actor wanted provider first valid (resolutionAtFirst resolution) of
      MkResolvedProviderData cell found stable provided present _ =>
        certify provided (MkStableProviderValue cell found stable present)
          (providerValueConstantTrace ne ke actor provider wanted provided suffix aligned valid resolution
            (MkStableProviderValue cell found stable present))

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
  quiet @{ne} @{ke} final = True -> FinalRowImage ne ke suffix projected ->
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

    0 readEntry : (wanted : key) -> (position : Elem wanted deps) ->
      (provided : value wanted **
        ( providerValueAt @{ne} @{ke} (l3r52ViewProviderAt (committedView snap) position) wanted first = Just provided,
          providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) =
            Just (l3r52ViewProviderAt (committedView snap) position),
          providerValueAt @{ne} @{ke} (l3r52ViewProviderAt (committedView snap) position) wanted projected = Just provided ))
    readEntry wanted position =
      case committedFinalProvider ne ke actor suffix aligned kept valid quietEnd providers snap wanted
        (l3r52ViewProviderAt (committedView snap) position)
        (l3r52ViewLookupAt ke (committedView snap) (uniqueDependencies (componentDependencies (fiberComponent (committedFiber snap)))) position) of
          (provided ** (providerKept, actual)) => case projectedProviderRead validProjected frame providerKept actual of
            (scan, same) => (provided ** (stableValuePresent actual, scan, same))

||| The providers of a retained Begin are already present and Active at
||| its source: none can be the consumer which just entered Reloading.
export
0 reachedOpeningTarget :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, opened, final, projected : SystemState name key value world error} ->
  (opening : BeginStep ne ke actor before opened) -> (suffix : Transitions opened final) ->
  AlignedTransitions name key world error value ne ke suffix -> FinalEpisodeAt ne ke actor suffix ->
  quiet @{ne} @{ke} final = True -> registryWellFormed @{ne} @{ke} projected = True ->
  FinalRowImage ne ke (MoreTransitions (beginTransition opening) suffix) projected ->
  (providers : List name) -> (snap : CommittedSnapshot name key world error value ne actor providers opened) ->
  stableProvider (fiberLifecycle (committedFiber snap)) = False ->
  resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (fiberComponent (committedFiber snap))))
    (registry projected) = Just (committedView snap)
reachedOpeningTarget {name} {key} {world} {error} {value} ne ke actor {before} {opened} {final} {projected}
    opening suffix aligned kept quietEnd validProjected frame providers snap unstable =
  resolveProjectedProviders {name} {key} {value} {world} {error} ne ke deps (registry projected) (committedView snap)
    (\wanted, position => readChosen wanted (l3r52ViewProviderAt (committedView snap) position)
      (l3r52ViewLookupAt ke (committedView snap) (uniqueDependencies (componentDependencies (fiberComponent (committedFiber snap)))) position))
  where
    0 deps : List key
    deps = dependencies (componentDependencies (fiberComponent (committedFiber snap)))

    0 readProvider : (wanted : key) -> (provider : name) -> (provided : value wanted) ->
      FinalEpisodeAt ne ke provider suffix -> StableProviderValue name key world error value ne ke provider wanted provided opened ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just provider
    readProvider wanted provider provided retained hit =
      case decEq @{ne} provider actor of
        Yes Refl => void (uninhabited (trans (sym unstable) (trans (cong (\row : Fiber name key value world error => stableProvider (fiberLifecycle row))
          (justInjective (trans (sym (committedLookup snap)) (stableValueFound hit)))) (stableValueLifecycle hit))))
        No other =>
          let 0 oldFound = trans (sym (l3r48CheckedForeignLookup ne ke provider before opened (LBegin actor) LBeginTag
                (beginEquation opening) other)) (stableValueFound hit) in
          let 0 installed = trans (foreignInstalledStable ne ke provider (LBegin actor) other before opened LBeginTag
                (checkedActionProjects ne ke (LBegin actor) before opened LBeginTag (beginEquation opening)))
                (installedTraceStart (finalEpisodeInstalled retained)) in
          let 0 keptSource = MkFinalEpisodeAt (InstalledStep (LBegin actor) LBeginTag (beginEquation opening) suffix
                installed (finalEpisodeInstalled retained)) (finalEpisodeActive retained) in
          fst (projectedProviderRead validProjected frame keptSource (MkStableProviderValue (stableValueFiber hit) oldFound
            (stableValueLifecycle hit) (trans (l3r53OwnedProviderRead ne ke provider wanted before (stableValueFiber hit) oldFound)
              (trans (sym (l3r53OwnedProviderRead ne ke provider wanted opened (stableValueFiber hit) (stableValueFound hit)))
                (stableValuePresent hit)))))

    0 readChosen : (wanted : key) -> (provider : name) -> viewLookup @{ke} wanted deps (committedView snap) = Just provider ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just provider
    readChosen wanted provider pick = case committedFinalProvider ne ke actor suffix aligned kept
      (checkedActionTargetValid ne ke (LBegin actor) before opened LBeginTag (beginEquation opening)) quietEnd providers snap wanted provider pick of
        (provided ** (retained, hit)) => readProvider wanted provider provided retained hit

export
0 runtimeRowRefl : {name, key, world, error : Type} -> {value : key -> Type} ->
  (row : Fiber name key value world error) -> RuntimeRowImage row row
runtimeRowRefl (MkFiber _ _ _ _ _) = SameRuntimeRow Refl

export
0 runtimeLookupRefl : {name, key, world, error : Type} -> {value : key -> Type} ->
  (seen : Maybe (Fiber name key value world error)) -> RuntimeLookupImage seen seen
runtimeLookupRefl Nothing = SameMissing
runtimeLookupRefl (Just row) = SamePresent (runtimeRowRefl row)
