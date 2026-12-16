module DGamma.CP5L3R62ActorAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ProgramAt
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

parameters {name, key, world, error : Type} {value : key -> Type}
           (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
           {first, cut, last : SystemState name key value world error} (whole : Transitions first last)
           (physical : Transitions first cut)
  ||| One actor at the literal consumed prefix. No selected letter is
  ||| allowed while uninstalled. All selected letters while installed
  ||| form a block from its stamped opening to the actually stored undo.
  public export
  data L3R62ActorAt : List (L3R61Forward whole) -> Type where
    L3R62Off : (0 absent : installedAt @{nameEq} actor cut = False) -> L3R62ActorAt []
    L3R62On :
      {selected : List (L3R61Forward whole)} ->
      {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
      {table : OwnedTable key value (componentProvisions component)} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {life : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)} ->
      (0 found : lookupFiber @{nameEq} actor (registry cut) = Just (MkFiber component parent bit table life)) ->
      (0 program : L3R62ProgramAt {name} {whole} component selected undo life) ->
      (0 stamp : L3R60EpisodeOrigin nameEq keyEq actor whole physical) ->
      (0 block : L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component cut
        (actionAfterState (episodeBegin stamp)) id undo selected) -> L3R62ActorAt selected
