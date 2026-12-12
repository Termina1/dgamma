module DGamma.R239RegistryEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionCommuteCore
import DGamma.R230EmptyNeighborFinish
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A distinct replacement does not touch the actual prepended head.
||| This is an ordered-list statement, not extensional map equality.
public export
0 r239ReplaceDistinctHead : {name : Type} -> {value : name -> Type} ->
  (nameEq : DecEq name) -> (actor, root : name) -> Not (actor = root) ->
  (changed : value actor) -> (fresh : value root) -> (rows : List (Binding name value)) ->
  replaceEntries @{nameEq} actor changed (Bind root fresh :: rows) =
  Bind root fresh :: replaceEntries @{nameEq} actor changed rows
r239ReplaceDistinctHead {name} {value} nameEq actor root foreign changed fresh rows =
  observe (decEq @{nameEq} actor root) Refl
  where
    0 observe : (tested : Dec (actor = root)) -> decEq @{nameEq} actor root = tested ->
      replaceEntries @{nameEq} actor changed (Bind root fresh :: rows) =
      Bind root fresh :: replaceEntries @{nameEq} actor changed rows
    observe (Yes same) _ = void (foreign same)
    observe (No _) observed = rewrite observed in Refl
