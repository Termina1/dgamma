module DGamma.CP5ReachedProjectionObserve

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProjectionEndpoint
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionRows
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5ReachedPruneInputs
import DGamma.CP5ReachedPruning
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 runtimeImageControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {l, r : Maybe (Fiber name key value world error)} -> RuntimeLookupImage l r -> FiberControlMaybeRelated l r
runtimeImageControls SameMissing = NoControlFibers
runtimeImageControls (SamePresent (SameRuntimeRow {parent} {bit} {l} {r} {life} _)) =
  SomeControlFibers (FibersControlRelated parent parent bit bit l r life life Refl Refl (lifecycleControlReflexive life))

||| The actual projected source tape reaches the original endpoint modulo
||| exactly its authenticated closing generations. This is the seed-side
||| premise consumed by the bilateral selected comparison.
export
0 reachedProjectionEndpointRelation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  (physical : ReachedTapeData ne ke protocol original) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan ne original index events ->
  (seed : ReachedProjectionTape ne ke protocol (closingNames index) Z original initial) ->
  (result : CanonicalEndpointRelation name key world error value ne ke final (projectedEnd seed) ** endpointWithdrawnNames result = closingNames index)
reachedProjectionEndpointRelation {name} {key} {world} {error} {value} {ne} {ke} {protocol} {final} {index} physical scan seed =
  (MkCanonicalEndpointRelation (closingNames index) (indexedDeletedGenerations index)
    (MkEffectStateRelated (sym (projectedFinalAmbient seed)) viewEffects)
    (\actor, outside => runtimeImageControls (presentImages actor outside)) gone
    (endpointNameHasWithdrawnGeneration pruning) ** Refl)
  where
    0 pruning : CanonicalEndpointRelation name key world error value ne ke final
      (MkSystemState (worldState final) (prunedRegistry (reachedClosingPruning (silentPruneData physical) scan)))
    pruning = reachedPruningEndpoint (silentPruneData physical) scan (reachedClosingPruning (silentPruneData physical) scan)

    0 atSeed : (actor : name) -> Maybe (Fiber name key value world error)
    atSeed actor = lookupFiber @{ne} actor (registry (projectedEnd seed))

    0 atFinal : (actor : name) -> Maybe (Fiber name key value world error)
    atFinal actor = lookupFiber @{ne} actor (registry final)

    0 notThere : (actor : name) -> Elem actor (closingNames index) -> atSeed actor = Nothing
    notThere actor omitted = omittedLookup omitted (projectedFinalFrame seed actor)

    0 gone : RawNamesWithdrawn ne (closingNames index) final (projectedEnd seed)
    gone actor omitted = case endpointNamesWithdrawn pruning actor omitted of
      NameAlreadyAbsent old _ => NameAlreadyAbsent old (notThere actor omitted)
      VestigialNameWithdrawn row found retiredBit phase empty _ =>
        VestigialNameWithdrawn row found retiredBit phase empty (notThere actor omitted)

    0 presentImages : (actor : name) -> Not (Elem actor (closingNames index)) -> RuntimeLookupImage (atFinal actor) (atSeed actor)
    presentImages actor outside = inspect (atFinal actor) Refl
      where
        0 inspect : (seen : Maybe (Fiber name key value world error)) -> atFinal actor = seen -> RuntimeLookupImage (atFinal actor) (atSeed actor)
        inspect Nothing reads = missing reads (atSeed actor) Refl (projectedByLookups reads Refl (projectedFinalFrame seed actor))
          where
            0 missing : atFinal actor = Nothing -> (seen : Maybe (Fiber name key value world error)) -> atSeed actor = seen ->
              ProjectedRow (closingNames index) actor (FinalEpisodeAt ne ke actor (NoTransitions {state = final})) Nothing seen ->
              RuntimeLookupImage (atFinal actor) (atSeed actor)
            missing equality _ actual NeverPresent = replace {p = \cell => RuntimeLookupImage {name} {key} {world} {error} {value} cell (atSeed actor)}
              (sym equality) (replace {p = RuntimeLookupImage {name} {key} {world} {error} {value} Nothing} (sym actual) SameMissing)
        inspect (Just old) reads = case projectedPresent old (projectedByLookups reads Refl (projectedFinalFrame seed actor)) outside of
          (new ** found) => case projectedFinalPresentImage ne ke final (projectedEnd seed) (projectedFinalFrame seed)
            (reachedQuiet physical) (reachedHealthy physical) (reachedOriginalFinalSeeds physical) actor new found of
              (owner ** (observed, image)) => replace {p = \row => RuntimeLookupImage (atFinal actor) row} (sym found)
                (replace {p = \row => RuntimeLookupImage row (Just new)} (sym observed) (SamePresent image))

    0 ownRows : (state : SystemState name key value world error) -> name -> List (Binding key value)
    ownRows state actor = bindings (effectTables (projectEffectState @{ne} state) actor)

    0 noRows : (state : SystemState name key value world error) -> (actor : name) ->
      lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry state) = Nothing -> ownRows state actor = []
    noRows state actor missing = rewrite missing in Refl

    0 relatedRows : (actor : name) -> (l, r : Maybe (Fiber name key value world error)) ->
      atFinal actor = l -> atSeed actor = r -> RuntimeLookupImage l r -> ownRows final actor = ownRows (projectedEnd seed) actor
    relatedRows actor _ _ old new SameMissing = trans (noRows final actor old) (sym (noRows _ actor new))
    relatedRows actor _ _ old new (SamePresent (SameRuntimeRow rows)) =
      trans (cong bindings (projectedActorTable ne actor final _ old))
        (trans rows (sym (cong bindings (projectedActorTable ne actor (projectedEnd seed) _ new))))

    0 viewEffects : (actor : name) -> ownRows final actor = ownRows (projectedEnd seed) actor
    viewEffects actor = case isElem @{ne} actor (closingNames index) of
      No outside => relatedRows actor (atFinal actor) (atSeed actor) Refl Refl (presentImages actor outside)
      Yes omitted => case gone actor omitted of
        NameAlreadyAbsent old missing => trans (noRows final actor old) (sym (noRows (projectedEnd seed) actor missing))
        VestigialNameWithdrawn row old _ _ empty missing => trans (cong bindings (projectedActorTable ne actor final row old))
          (trans empty (sym (noRows (projectedEnd seed) actor missing)))
