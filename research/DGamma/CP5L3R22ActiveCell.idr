module DGamma.CP5L3R22ActiveCell

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact native lookup of a complete unretired Active row in the Unit/Void
||| specialization. The actual table, inverse accumulator and view are kept;
||| this is not a lossy metadata observation or an endpoint relation.
public export
record L3R22ActiveCell
  {name : Type} (nameEq : DecEq name) (actor : name)
  (component : Component Void (const Unit) Unit Void) (parent : Parent name)
  (state : SystemState name Void (const Unit) Unit Void) where
  constructor MkL3R22ActiveCell
  cellTable : OwnedTable Void (const Unit) (componentProvisions component)
  cellUndo : LocalState Void (const Unit) Unit (componentProvisions component) ->
    LocalState Void (const Unit) Unit (componentProvisions component)
  cellView : View name (dependencies (componentDependencies component))
  0 cellLookup : lookupFiber @{nameEq} actor (registry state) =
    Just (MkFiber component parent False cellTable (Active cellUndo cellView))
