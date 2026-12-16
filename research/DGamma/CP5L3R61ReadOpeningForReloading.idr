module DGamma.CP5L3R61ReadOpeningForReloading

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OpeningSeed
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61TrackReloadingSpan
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked Begin's full program and identity undo at the start
||| of this very episode. Track its row physically to the later observed
||| Reloading lookup to identify the component, parent and view, rather
||| than supplying their equality across the interval.
public export
0 l3r61ReadOpeningForReloading :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} -> {prior : Transitions first cut} ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole prior) ->
  (component : Component key value world error) -> (parent : Parent name) ->
  (view : View name (dependencies (componentDependencies component))) ->
  {bit : Bool} -> {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (0 actual : lookupFiber @{nameEq} actor (registry cut) = Just (MkFiber component parent bit table (Reloading remaining undo view))) ->
  (seed : OwnedTable key value (componentProvisions component) **
    lookupFiber @{nameEq} actor (registry (actionAfterState (episodeBegin stamp))) =
      Just (MkFiber component parent False seed (Reloading (componentProgram component) id view)))
l3r61ReadOpeningForReloading {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {cut}
    stamp component parent view actual =
  case l3r48OpeningSeed nameEq keyEq actor (actionBeforeState (episodeBegin stamp))
      (actionAfterState (episodeBegin stamp)) (episodeBeginCheck stamp) of
    (seedComp ** seedParent ** seedTable ** seedView ** (_, _, opened)) =>
      case l3r61TrackReloadingSpan nameEq keyEq actor (episodeInsideInstalled stamp)
          seedComp seedParent False seedTable id seedView (componentProgram seedComp) opened (rewrite actual in Refl) of
        (endBit ** endTable ** endUndo ** endProgram ** tracked) =>
          replace {p = seedFor} (justInjective (trans (sym tracked) actual)) (seedTable ** opened)
  where
    0 seedFor : Fiber name key value world error -> Type
    seedFor (MkFiber c p _ _ (Reloading _ _ v)) =
      (seed : OwnedTable key value (componentProvisions c) **
        lookupFiber @{nameEq} actor (registry (actionAfterState (episodeBegin stamp))) =
          Just (MkFiber c p False seed (Reloading (componentProgram c) id v)))
    seedFor _ = Void
