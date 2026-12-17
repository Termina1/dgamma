module DGamma.CP5ExactSeedEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP4SupportQuiescence
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactProjectedRows
import DGamma.CP5L3R46LookupAtMember
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47ProviderOfInstalled
import DGamma.CP5L3R47SelectedInstalled
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 activeProjectedFromShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {old : Fiber name key value world error} -> {new : Maybe (Fiber name key value world error)} ->
  isActive (fiberLifecycle old) = True -> Not (Elem actor withdrawn) -> ExactProjectedRow withdrawn actor True (Just old) new ->
  (peer : Fiber name key value world error ** (new = Just peer, isActive (fiberLifecycle peer) = True))
activeProjectedFromShape {new = Nothing} _ outside (ExactBirthOmitted omitted) = void (outside omitted)
activeProjectedFromShape {new = Just peer} oldActive _ (ExactLiveRow _ shape) = case shape of
  ExactProjectedReloading => void (uninhabited (sym oldActive))
  ExactProjectedActive => (peer ** (Refl, Refl))

0 activeSourceFromShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {keep : Bool} -> {old : Maybe (Fiber name key value world error)} ->
  (new : Fiber name key value world error) -> isActive (fiberLifecycle new) = True -> ExactProjectedRow withdrawn actor keep old (Just new) ->
  (peer : Fiber name key value world error ** (old = Just peer, isActive (fiberLifecycle peer) = True))
activeSourceFromShape new active relation = case relation of
  ExactIdleRow _ => void (uninhabited (sym active))
  ExactLiveRow _ shape => case shape of
    ExactProjectedReloading => void (uninhabited (sym active))
    ExactProjectedActive => (_ ** (Refl, Refl))

0 seedActivePeer : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {withdrawn : List name} -> {old, next : SystemState name key value world error} ->
  ExactCutProjection ne withdrawn (NoTransitions {state = old}) next ->
  ((n : name) -> supportedActiveAt @{ne} n old = True -> Not (Elem n withdrawn)) ->
  (actor : name) -> (fiber : Fiber name key value world error) -> lookupFiber @{ne} actor (registry old) = Just fiber ->
  isActive (fiberLifecycle fiber) = True ->
  (peer : Fiber name key value world error ** (lookupFiber @{ne} actor (registry next) = Just peer, isActive (fiberLifecycle peer) = True))
seedActivePeer {name} {key} {world} {error} {value} ne {withdrawn} {old} {next} frame keepActive actor fiber found active =
  let 0 isKept = trans (l3r47ActiveAtLookup ne old actor fiber found) active in
    activeProjectedFromShape active (keepActive actor isKept)
      (replace {p = \mask => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor mask (Just fiber)
        (lookupFiber @{ne} actor (registry next))} (trans (exactFinalMaskEnd ne old actor) isKept)
        (exactProjectionByLookups found Refl (frame actor)))

0 sourceActivePeer : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {withdrawn : List name} -> {old, next : SystemState name key value world error} ->
  ExactCutProjection ne withdrawn (NoTransitions {state = old}) next ->
  (actor : name) -> (fiber : Fiber name key value world error) -> lookupFiber @{ne} actor (registry next) = Just fiber ->
  isActive (fiberLifecycle fiber) = True ->
  (peer : Fiber name key value world error ** (lookupFiber @{ne} actor (registry old) = Just peer, isActive (fiberLifecycle peer) = True))
sourceActivePeer ne frame actor fiber found active = activeSourceFromShape fiber active (exactProjectionByLookups Refl found (frame actor))

0 mirrorProviderHits : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (source, target : SystemState name key value world error) ->
  registryWellFormed @{ne} @{ke} target = True ->
  ((actor : name) -> (old : Fiber name key value world error) -> lookupFiber @{ne} actor (registry source) = Just old ->
    isActive (fiberLifecycle old) = True ->
    (peer : Fiber name key value world error ** (lookupFiber @{ne} actor (registry target) = Just peer, isActive (fiberLifecycle peer) = True))) ->
  EffectStateRelated ke (projectEffectState @{ne} source) (projectEffectState @{ne} target) ->
  (wanted : key) -> (actor : name) -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry source) = Just actor ->
  providerOf @{ne} @{ke} {value} {world} {error} wanted (registry target) = Just actor
mirrorProviderHits {name} {key} {world} {error} {value} ne ke source target valid peer effects wanted actor hit =
  case providerOfSound ne ke wanted actor (registry source) hit of
    picked => case peer actor (providerOfFiber picked) (providerOfLookup picked) (providerOfActive picked) of
      (fiber ** (found, active)) => l3r47ProviderOfInstalled ne ke wanted (registry target)
        (registryWellFormedPairwiseOpenAnchor ne ke target valid) actor fiber found active
        (trans (sym (memberCong (ownedValues (fiberTable (providerOfFiber picked))) (ownedValues (fiberTable fiber))
          (trans (sym (cong bindings (projectedActorTable ne actor source (providerOfFiber picked) (providerOfLookup picked))))
            (trans (tablesExact effects actor) (cong bindings (projectedActorTable ne actor target fiber found))))))
          (l3r47SelectedInstalled picked))
  where
    0 memberCong : (left, right : CoeffectContext key value) -> bindings left = bindings right -> memberKey @{ke} wanted left = memberKey @{ke} wanted right
    memberCong (MkCoeffectContext entries _) (MkCoeffectContext others _) rows =
      cong (\bindings => isJust (lookupEntries @{ke} wanted bindings)) rows

0 unchangedProvider : {name : Type} -> (l, r : Maybe name) ->
  ((actor : name) -> l = Just actor -> r = Just actor) -> ((actor : name) -> r = Just actor -> l = Just actor) -> l = r
unchangedProvider Nothing Nothing _ _ = Refl
unchangedProvider Nothing (Just n) _ back = back n Refl
unchangedProvider (Just n) right forward _ = sym (forward n Refl)

||| Source and physically projected seed have the same provider scan for
||| every key, read from real Active lookups and ordered binding equality.
export
0 exactSeedProviderAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> {old, next : SystemState name key value world error} ->
  registryWellFormed @{ne} @{ke} old = True -> registryWellFormed @{ne} @{ke} next = True ->
  ExactCutProjection ne withdrawn (NoTransitions {state = old}) next ->
  ((n : name) -> supportedActiveAt @{ne} n old = True -> Not (Elem n withdrawn)) ->
  EffectStateRelated ke (projectEffectState @{ne} old) (projectEffectState @{ne} next) ->
  (wanted : key) -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry old) = providerOf @{ne} @{ke} {value} {world} {error} wanted (registry next)
exactSeedProviderAgreement {name} {key} {world} {error} {value} ne ke {withdrawn} {old} {next} oldValid newValid frame kept effects wanted =
  unchangedProvider (providerOf @{ne} @{ke} {value} {world} {error} wanted (registry old)) (providerOf @{ne} @{ke} {value} {world} {error} wanted (registry next))
    (mirrorProviderHits ne ke old next newValid (seedActivePeer ne {withdrawn} {old} {next} frame kept) effects wanted)
    (mirrorProviderHits ne ke next old oldValid (sourceActivePeer ne {withdrawn} {old} {next} frame)
      (MkEffectStateRelated (sym (ambientExact effects)) (\n => sym (tablesExact effects n))) wanted)

0 sameResolution : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (left, right : Registry name key value world error) ->
  ((wanted : key) -> providerOf @{ne} @{ke} {value} {world} {error} wanted left = providerOf @{ne} @{ke} {value} {world} {error} wanted right) ->
  (deps : List key) -> resolveView @{ne} @{ke} {value} {world} {error} deps left = resolveView @{ne} @{ke} {value} {world} {error} deps right
sameResolution ne ke left right agreement [] = Refl
sameResolution {name} {key} {world} {error} {value} ne ke left right agreement (wanted :: rest) =
  consume (providerOf @{ne} @{ke} {value} {world} {error} wanted left) Refl (agreement wanted)
  where
    0 consume : (selected : Maybe name) ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted left = selected ->
      selected = providerOf @{ne} @{ke} {value} {world} {error} wanted right ->
      resolveView @{ne} @{ke} {value} {world} {error} (wanted :: rest) left = resolveView @{ne} @{ke} {value} {world} {error} (wanted :: rest) right
    consume Nothing readL selectR = rewrite readL in rewrite sym selectR in Refl
    consume (Just actor) readL selectR = rewrite readL in rewrite sym selectR in
      cong (map (ProviderView {k = wanted} actor)) (sameResolution {name} {key} {world} {error} {value} ne ke left right agreement rest)

0 sameTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (left, right : Registry name key value world error) ->
  ((wanted : key) -> providerOf @{ne} @{ke} {value} {world} {error} wanted left = providerOf @{ne} @{ke} {value} {world} {error} wanted right) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (tl, tr : OwnedTable key value (componentProvisions component)) ->
  (ll, lr : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)) ->
  targetFiber @{ne} @{ke} (MkFiber component parent bit tl ll) left = targetFiber @{ne} @{ke} (MkFiber component parent bit tr lr) right
sameTarget ne ke left right agreement component _ False _ _ _ _ = sameResolution ne ke left right agreement (dependencies (componentDependencies component))
sameTarget ne ke left right agreement _ _ True _ _ _ _ = Refl

0 forestRowsHealthy : {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {mask : Bool} -> {source : Maybe (Fiber name key value world error)} ->
  (target : Fiber name key value world error) -> ExactProjectedRow withdrawn actor mask source (Just target) -> fiberNotFailed target = True
forestRowsHealthy target frame = case frame of
  ExactIdleRow _ => Refl
  ExactLiveRow _ shape => case shape of
    ExactProjectedReloading => Refl
    ExactProjectedActive => Refl

0 exactSeedQuietFiber : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> {old, next : SystemState name key value world error} ->
  quiet @{ne} @{ke} old = True -> noFailedFibers old = True ->
  ((wanted : key) -> providerOf @{ne} @{ke} {value} {world} {error} wanted (registry old) = providerOf @{ne} @{ke} {value} {world} {error} wanted (registry next)) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  ExactProjectedRow withdrawn actor (supportedActiveAt @{ne} actor old) (lookupFiber @{ne} actor (registry old)) (Just cell) ->
  quietFiber @{ne} @{ke} cell (registry next) = True
exactSeedQuietFiber {name} {key} {world} {error} {value} ne ke {withdrawn} {old} {next} settled good agrees actor cell image =
  inspect (lookupFiber @{ne} actor (registry old)) Refl (supportedActiveAt @{ne} actor old) Refl image
  where
    0 idle : (row : Fiber name key value world error) -> lookupFiber @{ne} actor (registry old) = Just row ->
      supportedActiveAt @{ne} actor old = False -> quietFiber @{ne} @{ke} (exactIdleCell row) (registry next) = True
    idle row@(MkFiber comp parent bit table (Inactive Nothing)) found _ =
      trans (sym (cong isNothing (sameTarget ne ke (registry old) (registry next) agrees comp parent bit table emptyOwned (Inactive Nothing) (Inactive Nothing))))
        (quietFiberFromState ne ke old settled actor row found)
    idle row@(MkFiber _ _ _ _ (Inactive (Just _))) found _ = void (uninhabited (noFailureFromState ne old good actor row found))
    idle row@(MkFiber _ _ _ _ (Active _ _)) found unkept = void (uninhabited (trans (sym (l3r47ActiveAtLookup ne old actor row found)) unkept))
    idle row@(MkFiber _ _ _ _ (Reloading _ _ _)) found _ = void (uninhabited (quietFiberFromState ne ke old settled actor row found))
    idle row@(MkFiber _ _ _ _ (Unloading _ _ _)) found _ = void (uninhabited (quietFiberFromState ne ke old settled actor row found))

    0 live : (row : Fiber name key value world error) -> lookupFiber @{ne} actor (registry old) = Just row ->
      (there : Fiber name key value world error) -> ExactProjectedCursor row there -> quietFiber @{ne} @{ke} there (registry next) = True
    live _ found _ ExactProjectedReloading = void (uninhabited (quietFiberFromState ne ke old settled actor _ found))
    live _ found _ (ExactProjectedActive {comp} {parent} {retired} {l} {r} {lu} {ru} {view}) =
      trans (sym (cong (\target => targetMatches @{ne} target view)
        (sameTarget ne ke (registry old) (registry next) agrees comp parent retired l r (Active lu view) (Active ru view))))
        (quietFiberFromState ne ke old settled actor _ found)

    0 inspect : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry old) = seen ->
      (keep : Bool) -> supportedActiveAt @{ne} actor old = keep -> ExactProjectedRow withdrawn actor keep seen (Just cell) ->
      quietFiber @{ne} @{ke} cell (registry next) = True
    inspect (Just row) found _ mask frame = case frame of
      ExactIdleRow _ => idle row found mask
      ExactLiveRow _ shape => live row found cell shape

||| The physical projection is a quiet, healthy native seed, derived by
||| checking every projected row against its source shape and the actual
||| projected provider scan, not by accepting a guessed terminal state.
export
0 exactProjectedQuietHealthy : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> {old, next : SystemState name key value world error} ->
  registryWellFormed @{ne} @{ke} old = True -> registryWellFormed @{ne} @{ke} next = True ->
  quiet @{ne} @{ke} old = True -> noFailedFibers old = True -> ExactCutProjection ne withdrawn (NoTransitions {state = old}) next ->
  ((n : name) -> supportedActiveAt @{ne} n old = True -> Not (Elem n withdrawn)) ->
  EffectStateRelated ke (projectEffectState @{ne} old) (projectEffectState @{ne} next) ->
  (quiet @{ne} @{ke} next = True, noFailedFibers next = True)
exactProjectedQuietHealthy {name} {key} {world} {error} {value} ne ke {withdrawn} {old} {next} oldValid nextValid quietOld goodOld frame kept effects =
  allChecked (registryFibers (registry next)) (\actor, cell, member =>
    let 0 row = exactProjectionByLookups Refl (l3r46LookupAtMember ne (registry next) actor cell member) (frame actor) in
      (exactSeedQuietFiber ne ke quietOld goodOld (exactSeedProviderAgreement ne ke oldValid nextValid frame kept effects) actor cell
        (replace {p = \mask => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor mask
          (lookupFiber @{ne} actor (registry old)) (Just cell)} (exactFinalMaskEnd ne old actor) row), forestRowsHealthy cell row))
  where
    0 allChecked : (entries : List (Binding name (FiberAt name key value world error))) ->
      ((actor : name) -> (cell : Fiber name key value world error) -> Elem (Bind actor cell) entries ->
        (quietFiber @{ne} @{ke} cell (registry next) = True, fiberNotFailed cell = True)) ->
      (allRecursive (quietEntryFor @{ne} @{ke} {value} {world} {error} (registry next)) entries = True, allList (notFailedEntry {name} {key} {world} {error} {value}) entries = True)
    allChecked [] _ = (Refl, Refl)
    allChecked (Bind actor cell :: tail) checks = case checks actor cell Here of
      (quietOne, goodOne) => rewrite quietOne in rewrite goodOne in
        allChecked tail (\other, row, later => checks other row (There later))

||| Terminal inverse comparison, restricted to the two actual Active rows.
public export
0 SeedActiveUndo : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> SystemState name key value world error -> SystemState name key value world error -> Type
SeedActiveUndo {name} {key} {world} {error} {value} ne old next =
  (actor : name) -> {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {tl, tr : OwnedTable key value (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {ul, ur : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  lookupFiber @{ne} actor (registry old) = Just (MkFiber component parent bit tl (Active ul view)) ->
  lookupFiber @{ne} actor (registry next) = Just (MkFiber component parent bit tr (Active ur view)) ->
  AccumulatorRelated ul ur

export
0 exactSeedControlsOutside : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> {old, next : SystemState name key value world error} ->
  quiet @{ne} @{ke} old = True -> noFailedFibers old = True -> ExactCutProjection ne withdrawn (NoTransitions {state = old}) next ->
  SeedActiveUndo ne old next -> ControlEquivalentOutside ne withdrawn old next
exactSeedControlsOutside {name} {key} {world} {error} {value} ne ke {withdrawn} {old} {next} settled good frame histories actor outside =
  inspect (lookupFiber @{ne} actor (registry next)) Refl
  where
    0 idle : (row : Fiber name key value world error) -> lookupFiber @{ne} actor (registry old) = Just row ->
      supportedActiveAt @{ne} actor old = False -> FiberControlRelated row (exactIdleCell row)
    idle (MkFiber comp parent bit table (Inactive Nothing)) found mask =
      FibersControlRelated parent parent bit bit table emptyOwned (Inactive Nothing) (Inactive Nothing) Refl Refl (InactiveControls Refl)
    idle row@(MkFiber _ _ _ _ (Inactive (Just _))) found _ = void (uninhabited (noFailureFromState ne old good actor row found))
    idle row@(MkFiber _ _ _ _ (Active _ _)) found unkept = void (uninhabited (trans (sym (l3r47ActiveAtLookup ne old actor row found)) unkept))
    idle row@(MkFiber _ _ _ _ (Reloading _ _ _)) found _ = void (uninhabited (quietFiberFromState ne ke old settled actor row found))
    idle row@(MkFiber _ _ _ _ (Unloading _ _ _)) found _ = void (uninhabited (quietFiberFromState ne ke old settled actor row found))

    0 live : {row, peer : Fiber name key value world error} -> lookupFiber @{ne} actor (registry old) = Just row ->
      lookupFiber @{ne} actor (registry next) = Just peer -> ExactProjectedCursor row peer -> FiberControlRelated row peer
    live found _ ExactProjectedReloading = void (uninhabited (quietFiberFromState ne ke old settled actor _ found))
    live found there (ExactProjectedActive {parent} {retired} {l} {r} {lu} {ru} {view}) =
      FibersControlRelated parent parent retired retired l r (Active lu view) (Active ru view) Refl Refl
        (ActiveControls {error} (histories actor found there) Refl)

    0 missing : {0 l : Maybe (Fiber name key value world error)} -> {0 mask : Bool} ->
      ExactProjectedRow withdrawn actor mask l Nothing -> FiberControlMaybeRelated l Nothing
    missing ExactBothMissing = NoControlFibers
    missing (ExactBirthOmitted omitted) = void (outside omitted)

    0 present : (target : Fiber name key value world error) -> lookupFiber @{ne} actor (registry next) = Just target ->
      (source : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry old) = source ->
      {mask : Bool} -> supportedActiveAt @{ne} actor old = mask ->
      ExactProjectedRow withdrawn actor mask source (Just target) -> FiberControlMaybeRelated source (Just target)
    present target there (Just row) found mask relation = case relation of
      ExactIdleRow _ => SomeControlFibers (idle row found mask)
      ExactLiveRow _ shape => SomeControlFibers (live found there shape)

    0 inspect : (target : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry next) = target ->
      FiberControlMaybeRelated {name} {key} {world} {error} {value} (lookupFiber @{ne} actor (registry old)) (lookupFiber @{ne} actor (registry next))
    inspect Nothing there = replace {p = FiberControlMaybeRelated {name} {key} {world} {error} {value} (lookupFiber @{ne} actor (registry old))}
      (sym there) (missing (exactProjectionByLookups Refl there (frame actor)))
    inspect (Just target) there = replace {p = FiberControlMaybeRelated {name} {key} {world} {error} {value} (lookupFiber @{ne} actor (registry old))}
      (sym there) (present target there (lookupFiber @{ne} actor (registry old)) Refl (sym (exactFinalMaskEnd ne old actor))
        (exactProjectionByLookups Refl there (frame actor)))

||| Transfer the authenticated closing-name accounting from native leaf
||| pruning to the physically constructed exact seed. No inverse or
||| ambient observation from the pruning target is used here.
export
0 exactSeedEndpointRelation : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {old, next, pruned : SystemState name key value world error} ->
  (prune : CanonicalEndpointRelation name key world error value ne ke old pruned) ->
  quiet @{ne} @{ke} old = True -> noFailedFibers old = True ->
  ExactCutProjection ne (endpointWithdrawnNames prune) (NoTransitions {state = old}) next ->
  EffectStateRelated ke (projectEffectState @{ne} old) (projectEffectState @{ne} next) -> SeedActiveUndo ne old next ->
  (result : CanonicalEndpointRelation name key world error value ne ke old next **
    endpointWithdrawnNames result = endpointWithdrawnNames prune)
exactSeedEndpointRelation {name} {key} {world} {error} {value} ne ke {old} {next} prune settled healthy frame effects undo =
  (MkCanonicalEndpointRelation (endpointWithdrawnNames prune) (endpointWithdrawnGenerations prune) effects
    (exactSeedControlsOutside ne ke settled healthy frame undo) gone (endpointNameHasWithdrawnGeneration prune) ** Refl)
  where
    0 gone : RawNamesWithdrawn ne (endpointWithdrawnNames prune) old next
    gone actor omitted = case endpointNamesWithdrawn prune actor omitted of
      NameAlreadyAbsent oldMissing _ => NameAlreadyAbsent oldMissing (exactOmittedLookup omitted (frame actor))
      VestigialNameWithdrawn row found retiredBit phase empty _ =>
        VestigialNameWithdrawn row found retiredBit phase empty (exactOmittedLookup omitted (frame actor))
