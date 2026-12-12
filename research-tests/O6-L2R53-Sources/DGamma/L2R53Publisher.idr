module DGamma.L2R53Publisher

import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R16AnchorStates

%default total
%unbound_implicits off

||| Reuse the anchor's actual declaration, not just its observed key.
||| The new component will change the program, not the provision spec.
public export
publisherSpec : Bool -> CoeffectSpec Bool
publisherSpec key = componentProvisions (anchorComponent key)

||| The table is confined to the same singleton in the actual declaration.
public export
publisherTable : (key : Bool) -> OwnedTable Bool (\_ => Unit) (publisherSpec key)
publisherTable key = MkOwnedTable
  (MkCoeffectContext [Bind key ()] (UniqueCons (\member => uninhabited member) UniqueNil))
  (\candidate, present => present)
