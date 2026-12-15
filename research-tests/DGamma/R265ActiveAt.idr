module DGamma.R265ActiveAt

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| An exact active row at one cut. The table and undo accumulator are
||| those of the native row; no normalized row is substituted.
public export
record R265ActiveAt
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (owner : name) (at : SystemState name key value world error) where
  constructor MkR265ActiveAt
  activeComponent : Component key value world error
  activeParent : Parent name
  activeRetired : Bool
  activeTable : OwnedTable key value (componentProvisions activeComponent)
  activeUndo : LocalState key value world (componentProvisions activeComponent) ->
    LocalState key value world (componentProvisions activeComponent)
  activeView : View name (dependencies (componentDependencies activeComponent))
  0 activeFound : lookupFiber @{nameEq} {name} {key} {value} {world} {error} owner (registry at) =
    Just (MkFiber activeComponent activeParent activeRetired activeTable (Active activeUndo activeView))
