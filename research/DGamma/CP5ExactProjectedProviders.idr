module DGamma.CP5ExactProjectedProviders

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactProjectedRows
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47ProviderOfInstalled
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R52QuietStableActive
import DGamma.CP5L3R52ResolveSuccessfulEntries
import DGamma.CP5L3R52ViewLookupAt
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R53OwnedProviderRead
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The shape and exact ordered rows supplied by a projected native prefix.
||| This says nothing about equality of the two ambient states.
public export
record ExactProjectedProviders {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (withdrawn : List name)
  {before, final : SystemState name key value world error} (suffix : Transitions before final)
  (cut : SystemState name key value world error) where
  constructor MkExactProjectedProviders
  0 providerShape : ExactCutProjection ne withdrawn suffix cut
  0 providerRows : (actor : name) -> exactFinalMask ne suffix actor = True ->
    bindings (effectTables (projectEffectState @{ne} before) actor) = bindings (effectTables (projectEffectState @{ne} cut) actor)
  0 providerCutValid : registryWellFormed @{ne} @{ke} cut = True
  0 finalActiveRetained : (actor : name) -> supportedActiveAt @{ne} actor final = True -> Not (Elem actor withdrawn)

0 scanOrderedKey : {key : Type} -> {value : key -> Type} -> (ke : DecEq key) -> (k : key) ->
  (left, right : CoeffectContext key value) -> bindings left = bindings right -> lookupBinding @{ke} k left = lookupBinding @{ke} k right
scanOrderedKey ke k (MkCoeffectContext es _) (MkCoeffectContext fs _) same = cong (lookupEntries @{ke} k) same

||| Read one actual provider in the projected registry. Its original
||| resolved value is retained even though ambient and undo functions need
||| not be identical. No additional resolver behavior is assumed.
export
0 exactProjectedProvider : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} ->
  {before, final, cut : SystemState name key value world error} -> {suffix : Transitions before final} ->
  (frame : ExactProjectedProviders ne ke withdrawn suffix cut) -> AlignedTransitions name key world error value ne ke suffix ->
  (actor : name) -> (wanted : key) -> (provided : value wanted) -> exactFinalMask ne suffix actor = True ->
  StableProviderValue name key world error value ne ke actor wanted provided before ->
  (providerOf @{ne} @{ke} {value} {world} {error} wanted (registry cut) = Just actor, providerValueAt @{ne} @{ke} actor wanted cut = Just provided)
exactProjectedProvider {name} {key} {world} {error} {value} {ne} {ke} {withdrawn} {before} {cut} {suffix}
    frame aligned actor wanted provided kept snapshot =
  readImage (stableValueFiber snapshot) (lookupFiber @{ne} actor (registry cut)) (stableValueFound snapshot) Refl Refl
    (replace {p = \source => ExactProjectedRow withdrawn actor (exactFinalMask ne suffix actor) source
      (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry cut))}
      (stableValueFound snapshot) (providerShape frame actor))
  where
    0 report : (old, next : Fiber name key value world error) -> lookupFiber @{ne} actor (registry before) = Just old ->
      lookupFiber @{ne} actor (registry cut) = Just next -> isActive (fiberLifecycle next) = True ->
      (providerOf @{ne} @{ke} {value} {world} {error} wanted (registry cut) = Just actor, providerValueAt @{ne} @{ke} actor wanted cut = Just provided)
    report old next oldFound nextFound active =
      (l3r47ProviderOfInstalled ne ke wanted (registry cut)
        (registryWellFormedPairwiseOpenAnchor ne ke cut (providerCutValid frame)) actor next nextFound active (cong isJust hasKey),
       trans (l3r53OwnedProviderRead ne ke actor wanted cut next nextFound) hasKey)
      where
        0 hasKey : lookupBinding @{ke} wanted (ownedValues (fiberTable next)) = Just provided
        hasKey = trans (sym (scanOrderedKey ke wanted (ownedValues (fiberTable old)) (ownedValues (fiberTable next))
          (trans (sym (cong bindings (projectedActorTable ne actor before old oldFound)))
            (trans (providerRows frame actor kept) (cong bindings (projectedActorTable ne actor cut next nextFound))))))
          (trans (sym (l3r53OwnedProviderRead ne ke actor wanted before old oldFound)) (stableValuePresent snapshot))

    0 readImage : (old : Fiber name key value world error) -> (target : Maybe (Fiber name key value world error)) ->
      lookupFiber @{ne} actor (registry before) = Just old -> lookupFiber @{ne} actor (registry cut) = target ->
      {0 bit : Bool} -> exactFinalMask ne suffix actor = bit -> ExactProjectedRow withdrawn actor bit (Just old) target ->
      (providerOf @{ne} @{ke} {value} {world} {error} wanted (registry cut) = Just actor, providerValueAt @{ne} @{ke} actor wanted cut = Just provided)
    readImage old Nothing oldFound nextFound matches (ExactBirthOmitted omitted) =
      void (finalActiveRetained frame actor (snd (exactMaskCertificate ne ke actor aligned kept)) omitted)
    readImage old (Just target) oldFound nextFound matches seen = case seen of
      ExactIdleRow _ => void (uninhabited (trans (sym matches) kept))
      ExactLiveRow _ shape => case shape of
        ExactProjectedActive => report _ _ oldFound nextFound Refl
        ExactProjectedReloading =>
          void (uninhabited (trans (sym (stableValueLifecycle snapshot))
            (cong (\f : Fiber name key value world error => stableProvider (fiberLifecycle f))
              (justInjective (trans (sym (stableValueFound snapshot)) oldFound)))))

0 resolvedMaskStart : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, provider : name} -> {wanted : key} ->
  {first, final : SystemState name key value world error} -> {suffix : Transitions first final} ->
  ConsumerResolutionConstant name key world error value ne ke actor wanted provider suffix ->
  resolvedProviderAt @{ne} @{ke} actor wanted provider first = True
resolvedMaskStart (ResolutionConstantEnd hit) = hit
resolvedMaskStart (ResolutionConstantStep _ _ hit _) = hit

||| The actual committed supplier is continuously installed through the
||| consumer's final episode and remains Active at the quiet endpoint.
export
0 exactCommittedProvider : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, final : SystemState name key value world error} -> (suffix : Transitions before final) ->
  AlignedTransitions name key world error value ne ke suffix -> exactFinalMask ne suffix actor = True ->
  registryWellFormed @{ne} @{ke} before = True -> quiet @{ne} @{ke} final = True ->
  (providers : List name) -> (snap : CommittedSnapshot name key world error value ne actor providers before) ->
  (wanted : key) -> (provider : name) ->
  viewLookup @{ke} wanted (dependencies (componentDependencies (fiberComponent (committedFiber snap)))) (committedView snap) = Just provider ->
  (provided : value wanted **
    (exactFinalMask ne suffix provider = True, StableProviderValue name key world error value ne ke provider wanted provided before))
exactCommittedProvider {name} {key} {world} {error} {value} ne ke actor {before} {final} suffix aligned kept valid quietEnd providers snap wanted provider chosen =
  visit (resolvedConstantInstalledTrace ne ke actor wanted provider providers suffix (fst (exactMaskCertificate ne ke actor aligned kept)) snap chosen)
  where
    0 result : Type
    result = (provided : value wanted **
      (exactFinalMask ne suffix provider = True, StableProviderValue name key world error value ne ke provider wanted provided before))
    0 certify : (provided : value wanted) -> StableProviderValue name key world error value ne ke provider wanted provided before ->
      ProviderValueTraceResult name key world error value ne ke provider wanted provided suffix -> result
    certify provided snapshot (MkProviderValueTraceResult _ atEnd _ installed) =
      (provided ** (exactMaskFromInstallation installed
        (trans (l3r47ActiveAtLookup ne final provider (stableValueFiber atEnd) (stableValueFound atEnd))
          (l3r52QuietStableActive ne ke final quietEnd provider (stableValueFiber atEnd) (stableValueFound atEnd) (stableValueLifecycle atEnd))),
        snapshot))
    0 visit : ConsumerResolutionConstant name key world error value ne ke actor wanted provider suffix -> result
    visit resolved = case resolvedProviderData ne ke actor wanted provider before valid (resolvedMaskStart resolved) of
      MkResolvedProviderData cell found stable provided present _ =>
        certify provided (MkStableProviderValue cell found stable present)
          (providerValueConstantTrace ne ke actor provider wanted provided suffix aligned valid resolved
            (MkStableProviderValue cell found stable present))

0 resolveMaskedView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (deps : List key) ->
  (fibers : Registry name key value world error) -> (view : View name deps) ->
  ((wanted : key) -> (at : Elem wanted deps) -> providerOf @{ne} @{ke} {value} {world} {error} wanted fibers = Just (l3r52ViewProviderAt view at)) ->
  resolveView @{ne} @{ke} {value} {world} {error} deps fibers = Just view
resolveMaskedView ne ke [] fibers EmptyView reads = Refl
resolveMaskedView {name} {value} {world} {error} ne ke (key :: tail) fibers (ProviderView n view) reads =
  rewrite reads key Here in
  rewrite resolveMaskedView {name} {value} {world} {error} ne ke tail fibers view (\wanted, later => reads wanted (There later)) in Refl

||| Recheck a retained Advance's whole view and dependent capability at
||| its projected cut, using exact retained rows even with different world.
export
0 exactProjectedCommitted : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> {withdrawn : List name} ->
  {before, final, projected : SystemState name key value world error} -> (suffix : Transitions before final) ->
  AlignedTransitions name key world error value ne ke suffix -> exactFinalMask ne suffix actor = True ->
  registryWellFormed @{ne} @{ke} before = True -> quiet @{ne} @{ke} final = True ->
  ExactProjectedProviders ne ke withdrawn suffix projected ->
  (providers : List name) -> (snap : CommittedSnapshot name key world error value ne actor providers before) ->
  (resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (fiberComponent (committedFiber snap))))
      (registry projected) = Just (committedView snap),
   resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (fiberComponent (committedFiber snap))))
     (committedView snap) (registry projected) =
   resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (fiberComponent (committedFiber snap))))
     (committedView snap) (registry before))
exactProjectedCommitted {name} {key} {value} {world} {error} ne ke actor {before} {final} {projected}
    suffix aligned kept valid quietEnd frame providers snap =
  (resolveMaskedView {name} {value} {world} {error} ne ke deps (registry projected) (committedView snap)
     (\wanted, position => case readEntry wanted position of (_ ** (_, scan, _)) => scan),
   case l3r52ResolveSuccessfulEntries ne ke deps before projected (committedView snap) (committedView snap)
     (\wanted, position => case readEntry wanted position of (provided ** (source, _, target)) => (provided ** (source, target))) of
       (_ ** (source, target)) => trans target (sym source))
  where
    0 deps : List key
    deps = dependencies (componentDependencies (fiberComponent (committedFiber snap)))

    0 readEntry : (wanted : key) -> (position : Elem wanted deps) ->
      (provided : value wanted **
        (providerValueAt @{ne} @{ke} (l3r52ViewProviderAt (committedView snap) position) wanted before = Just provided,
         providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just (l3r52ViewProviderAt (committedView snap) position),
         providerValueAt @{ne} @{ke} (l3r52ViewProviderAt (committedView snap) position) wanted projected = Just provided))
    readEntry wanted position = case exactCommittedProvider ne ke actor suffix aligned kept valid quietEnd providers snap wanted
        (l3r52ViewProviderAt (committedView snap) position)
        (l3r52ViewLookupAt ke (committedView snap) (uniqueDependencies (componentDependencies (fiberComponent (committedFiber snap)))) position) of
      (provided ** (providerKept, actual)) => case exactProjectedProvider frame aligned _ wanted provided providerKept actual of
        (scan, same) => (provided ** (stableValuePresent actual, scan, same))

||| A final Begin already has all its final providers available at the
||| actual source cut; each is foreign to the consumer's opening move.
export
0 exactProjectedOpening : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> {withdrawn : List name} ->
  {before, opened, final, projected : SystemState name key value world error} ->
  (opening : BeginStep ne ke actor before opened) -> (suffix : Transitions opened final) ->
  AlignedTransitions name key world error value ne ke suffix -> exactFinalMask ne suffix actor = True ->
  quiet @{ne} @{ke} final = True -> ExactProjectedProviders ne ke withdrawn (MoreTransitions (beginTransition opening) suffix) projected ->
  (providers : List name) -> (snap : CommittedSnapshot name key world error value ne actor providers opened) ->
  stableProvider (fiberLifecycle (committedFiber snap)) = False ->
  resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (fiberComponent (committedFiber snap))))
    (registry projected) = Just (committedView snap)
exactProjectedOpening {name} {key} {value} {world} {error} ne ke actor {before} {opened} {final} {projected} opening suffix aligned
    kept quietEnd frame providers snap unstable =
  resolveMaskedView {name} {key} {value} {world} {error} ne ke deps (registry projected) (committedView snap)
    (\wanted, position => readChosen wanted (l3r52ViewProviderAt (committedView snap) position)
      (l3r52ViewLookupAt ke (committedView snap) (uniqueDependencies (componentDependencies (fiberComponent (committedFiber snap)))) position))
  where
    0 deps : List key
    deps = dependencies (componentDependencies (fiberComponent (committedFiber snap)))

    0 checkedOpening : AlignedTransitions name key world error value ne ke (MoreTransitions (beginTransition opening) suffix)
    checkedOpening = AlignedStep (LBegin actor) LBeginTag (beginEquation opening) suffix aligned

    0 readProvider : (wanted : key) -> (provider : name) -> (provided : value wanted) -> exactFinalMask ne suffix provider = True ->
      StableProviderValue name key world error value ne ke provider wanted provided opened ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just provider
    readProvider wanted provider provided retained hit = case decEq @{ne} provider actor of
      Yes Refl => void (uninhabited (trans (sym unstable) (trans (cong (\row : Fiber name key value world error => stableProvider (fiberLifecycle row))
        (justInjective (trans (sym (committedLookup snap)) (stableValueFound hit)))) (stableValueLifecycle hit))))
      No apart =>
        let 0 oldFound = trans (sym (l3r48CheckedForeignLookup ne ke provider before opened (LBegin actor) LBeginTag
              (beginEquation opening) apart)) (stableValueFound hit)
            0 sameInstall = foreignInstalledStable ne ke provider (LBegin actor) apart before opened LBeginTag
              (checkedActionProjects ne ke (LBegin actor) before opened LBeginTag (beginEquation opening)) in
          fst (exactProjectedProvider frame checkedOpening provider wanted provided
            (trans (exactMaskForeignSuffix ne (beginTransition opening) suffix provider sameInstall) retained)
            (MkStableProviderValue (stableValueFiber hit) oldFound (stableValueLifecycle hit)
              (trans (l3r53OwnedProviderRead ne ke provider wanted before (stableValueFiber hit) oldFound)
                (trans (sym (l3r53OwnedProviderRead ne ke provider wanted opened (stableValueFiber hit) (stableValueFound hit)))
                  (stableValuePresent hit)))))

    0 readChosen : (wanted : key) -> (provider : name) -> viewLookup @{ke} wanted deps (committedView snap) = Just provider ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted (registry projected) = Just provider
    readChosen wanted provider pick = case exactCommittedProvider ne ke actor suffix aligned kept
      (checkedActionTargetValid ne ke (LBegin actor) before opened LBeginTag (beginEquation opening)) quietEnd providers snap wanted provider pick of
      (provided ** (retained, hit)) => readProvider wanted provider provided retained hit
