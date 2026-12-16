module DGamma.L2R60NoReleaseIterator

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes

%default total
%unbound_implicits off

||| Pure checked release/root routes contain no actual LAdvance occurrence,
||| regardless of the ownership or possible effect-state origin.
export
0 noReleaseIterator : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {actor : name} -> {end : SystemState name key value world error} ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots end) ->
  IteratorStage name key world error value actor (releaseRouteTrace run) -> Void
noReleaseIterator {name} {key} {world} {error} {value} {ne} {ke} {ambient} run
  (StageFromAdvance ne' ke' actor rule checked occurs foundCell found remaining acc view life step rest reach) =
  noAdvance run occurs Refl
  where
    0 noRootAdvance : {source, end, before, after : SystemState name key value world error} ->
      {roots : List (name, Component key value world error)} ->
      {0 selected : Transition before after} ->
      (tail : RootRoute {name} {key} {world} {error} {value} ne ke roots source end) ->
      OccursIn selected (rootRouteTrace tail) -> isLifecycleAction (transitionAction selected) = True -> Void
    noRootAdvance RootsDone occurrence _ = noOccurrenceInEmpty occurrence
    noRootAdvance (RootStep _ _ _ _) OccursHere lifecycle = case lifecycle of Refl impossible
    noRootAdvance (RootStep _ _ _ tail) (OccursLater later) lifecycle = noRootAdvance tail later lifecycle

    0 noAdvance : {source : Registry name key value world error} -> {word : List name} ->
      {roots : List (name, Component key value world error)} ->
      {end, before, after : SystemState name key value world error} -> {0 selected : Transition before after} ->
      (tail : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source word roots end) ->
      OccursIn selected (releaseRouteTrace tail) -> isLifecycleAction (transitionAction selected) = True -> Void
    noAdvance (ReleasesDone arrivals) occurred lifecycle = noRootAdvance arrivals occurred lifecycle
    noAdvance (ReleaseStep _ _ _) OccursHere lifecycle = case lifecycle of Refl impossible
    noAdvance (ReleaseStep _ _ tail) (OccursLater later) lifecycle = noAdvance tail later lifecycle
