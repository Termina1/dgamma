module DGamma.L2R66DeclarationRoster

import Data.List
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| Forget the runtime cells, retaining physical order, names and the keys
||| declared by each component (not its current owned table).
public export
declarationRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  List (Binding name (FiberAt name key value world error)) -> List (name, List key)
declarationRoster [] = []
declarationRoster (Bind actor row :: rest) =
  (actor, dependencies (componentProvisions (fiberComponent row))) :: declarationRoster rest
