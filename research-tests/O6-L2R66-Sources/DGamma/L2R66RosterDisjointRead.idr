module DGamma.L2R66RosterDisjointRead

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66RosterDisjoint

%default total
%unbound_implicits off

||| Reflection to the actual production admission guard.
export
0 rosterDisjointRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ke : DecEq key) -> (claim : CoeffectSpec key) ->
  (rows : List (Binding name (FiberAt name key value world error))) ->
  rosterDisjoint ke (dependencies claim) (declarationRoster {name} {key} {world} {error} {value} rows) =
  provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} claim rows
rosterDisjointRead ke claim [] = Refl
rosterDisjointRead ke claim (Bind _ row :: rest) =
  cong (\tailClear => not (provisionOverlap @{ke} claim (componentProvisions (fiberComponent row))) && tailClear)
    (rosterDisjointRead ke claim rest)
