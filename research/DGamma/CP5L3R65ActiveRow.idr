module DGamma.CP5L3R65ActiveRow

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| A dependent read of one actual Active row, preserving its stored undo.
public export
record L3R65ActiveRow
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (state : SystemState name key value world error) (actor : name) where
  constructor MkL3R65ActiveRow
  0 activeComponent : Component key value world error
  0 activeParent : Parent name
  0 activeBit : Bool
  0 activeTable : OwnedTable key value (componentProvisions activeComponent)
  0 activeUndo : LocalState key value world (componentProvisions activeComponent) ->
    LocalState key value world (componentProvisions activeComponent)
  0 activeView : View name (dependencies (componentDependencies activeComponent))
  0 activeLookup : lookupFiber @{nameEq} actor (registry state) =
    Just (MkFiber activeComponent activeParent activeBit activeTable (Active activeUndo activeView))
