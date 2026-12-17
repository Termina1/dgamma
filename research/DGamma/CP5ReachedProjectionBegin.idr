module DGamma.CP5ReachedProjectionBegin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ReachedProjectionAdvance
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionRows
import DGamma.CP5O20BeginObservationSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Rebuild a retained Begin from an actually empty original seed and the
||| live provider rows at the projected cut. The two empty owned tables
||| need not contain the same erased proof.
export
0 reachedBegin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, opened, final, projected : SystemState name key value world error} ->
  (opening : BeginStep ne ke actor before opened) -> (suffix : Transitions opened final) ->
  AlignedTransitions name key world error value ne ke suffix -> FinalEpisodeAt ne ke actor suffix ->
  quiet @{ne} @{ke} final = True -> registryWellFormed @{ne} @{ke} projected = True ->
  worldState projected = worldState before ->
  FinalRowImage ne ke (MoreTransitions (beginTransition opening) suffix) projected ->
  ((cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry before) = Just cell ->
    lookupFiber @{ne} actor (registry projected) = Just (idleProjection cell)) ->
  ((cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry before) = Just cell ->
    bindings (ownedValues (fiberTable cell)) = []) ->
  RecheckedOwnerStep ne ke (LBegin actor) LBeginTag opened projected
reachedBegin {name} {key} {world} {error} {value} ne ke actor {before} {opened} {final} {projected}
    opening suffix aligned keptNext quietEnd valid worldEq frame selectedIdle seed =
  build (o20ObserveActualBegin ne ke actor before opened opening)
  where
    0 build : O20BeginObservation name key world error value ne ke actor before opened ->
      RecheckedOwnerStep ne ke (LBegin actor) LBeginTag opened projected
    build (MkO20BeginObservation component parent table view found resolved afterShape) =
      replaceOwnerStep ne ke (LBegin actor) LBeginTag LBeginTag source (idleProjection source) target
        (MkFiber component parent False emptyOwned (Reloading (componentProgram component) id view))
        (worldState before) before opened projected found (selectedIdle source found) valid openingRaw
        (rewrite found in rewrite resolved in Refl)
        (rewrite idleRead in rewrite projectedTarget in rewrite worldEq in Refl)
        (SameRuntimeRow (seed source found))
      where
        0 openingRaw : applyAction @{ne} @{ke} (LBegin actor) before = Just (LBeginTag, opened)
        openingRaw = checkedActionProjects ne ke (LBegin actor) before opened LBeginTag (beginEquation opening)

        0 source : Fiber name key value world error
        source = MkFiber component parent False table (Inactive Nothing)

        0 target : Fiber name key value world error
        target = MkFiber component parent False table (Reloading (componentProgram component) id view)

        0 atOpen : lookupFiber @{ne} actor (registry opened) = Just target
        atOpen = trans (cong (\state : SystemState name key value world error => lookupFiber @{ne} actor (registry state)) (sym afterShape))
          (lookupReplacedFiber @{ne} actor source target (registry before) found)

        0 idleRead : lookupFiber @{ne} actor (registry projected) = Just (MkFiber component parent False emptyOwned (Inactive Nothing))
        idleRead = selectedIdle source found

        0 projectedTarget : resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component))
          (registry projected) = Just view
        projectedTarget = reachedOpeningTarget ne ke actor {projected} opening suffix aligned keptNext quietEnd valid frame
          (viewProviders view) (MkCommittedSnapshot target atOpen view Refl Refl) Refl
