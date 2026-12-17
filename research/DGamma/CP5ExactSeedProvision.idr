module DGamma.CP5ExactSeedProvision

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactProjectedRows
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

export
0 exactSourceBoundary : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last, before, current : SystemState name key value world error} ->
  {whole : Transitions first last} -> (edge : Transition before current) -> OccursIn edge whole ->
  TraceComponentsTotal ne ke whole -> TransitionComponentTotal ne ke edge
exactSourceBoundary _ OccursHere (TraceComponentsTotalStep _ _ current _) = current
exactSourceBoundary edge (OccursLater later) (TraceComponentsTotalStep _ _ _ further) = exactSourceBoundary edge later further

||| Lift genuine trace provision-totality at a new projected boundary.
||| If the projected actor is Active, the live mask supplies an Active
||| source peer, and exact Def.19 row factoring gives all its literal keys.
export
0 exactSeedBoundary : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> (actor : name) ->
  {source, end, projected : SystemState name key value world error} -> (suffix : Transitions source end) ->
  ExactCutProjection ne withdrawn suffix projected ->
  (exactFinalMask ne suffix actor = True -> bindings (effectTables (projectEffectState @{ne} source) actor) =
    bindings (effectTables (projectEffectState @{ne} projected) actor)) ->
  ((cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry source) = Just cell ->
    isActive (fiberLifecycle cell) = True -> ActiveFiberProvidesAll ke cell) ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry projected) = Just cell ->
  isActive (fiberLifecycle cell) = True -> ActiveFiberProvidesAll ke cell
exactSeedBoundary {name} {key} {world} {error} {value} ne ke {withdrawn} actor {source} {projected} suffix frame rows original cell found active =
  inspect cell found active (lookupFiber @{ne} actor (registry source)) Refl (exactFinalMask ne suffix actor) Refl
    (exactProjectionByLookups Refl found (frame actor))
  where
    0 activeRows : {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
      (left, right : OwnedTable key value (componentProvisions component)) ->
      {lu, ru : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {view : View name (dependencies (componentDependencies component))} ->
      lookupFiber @{ne} actor (registry source) = Just (MkFiber component parent bit left (Active lu view)) ->
      lookupFiber @{ne} actor (registry projected) = Just (MkFiber component parent bit right (Active ru view)) ->
      exactFinalMask ne suffix actor = True -> ActiveFiberProvidesAll ke (MkFiber component parent bit right (Active ru view))
    activeRows (MkOwnedTable (MkCoeffectContext entries lup) inScope) (MkOwnedTable (MkCoeffectContext new rup) otherScope) leftAt rightAt kept wanted authorized =
      trans (sym (cong (isJust . lookupEntries @{ke} wanted)
        (trans (sym (cong bindings (projectedActorTable ne actor source _ leftAt)))
          (trans (rows kept) (cong bindings (projectedActorTable ne actor projected _ rightAt))))))
        (original _ leftAt Refl wanted authorized)

    0 inspect : (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry projected) = Just cell -> isActive (fiberLifecycle cell) = True ->
      (old : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry source) = old ->
      (mask : Bool) -> exactFinalMask ne suffix actor = mask -> ExactProjectedRow withdrawn actor mask old (Just cell) -> ActiveFiberProvidesAll ke cell
    inspect cell rightFound active (Just originalCell) oldFound _ kept image = case image of
      ExactIdleRow _ => void (uninhabited active)
      ExactLiveRow _ cursor => live oldFound rightFound active kept cursor
      where
        0 live : {left, right : Fiber name key value world error} ->
          lookupFiber @{ne} actor (registry source) = Just left -> lookupFiber @{ne} actor (registry projected) = Just right ->
          isActive (fiberLifecycle right) = True -> exactFinalMask ne suffix actor = True -> ExactProjectedCursor left right ->
          ActiveFiberProvidesAll ke right
        live _ _ active _ ExactProjectedReloading = void (uninhabited active)
        live oldAt newAt _ kept (ExactProjectedActive {l} {r}) = activeRows l r oldAt newAt kept

public export
0 SeedActorProvides : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> name -> SystemState name key value world error -> Type
SeedActorProvides {name} {key} {world} {error} {value} ne ke actor state =
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry state) = Just cell ->
  isActive (fiberLifecycle cell) = True -> ActiveFiberProvidesAll ke cell
