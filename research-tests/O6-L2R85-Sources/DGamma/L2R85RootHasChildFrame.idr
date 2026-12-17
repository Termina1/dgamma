module DGamma.L2R85RootHasChildFrame

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R76RootInsertSnapshot

%default total
%unbound_implicits off

||| A fresh Root row cannot introduce a child, even when the name tested
||| is different from the inserted name. Keep the actual ordered rows.
export
0 rootHasChildFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, root : name) ->
  (comp : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) a = Just (OInsertTag, b)) ->
  hasChild @{ne} {name} {key} {world} {error} {value} owner (registry b) =
  hasChild @{ne} {name} {key} {world} {error} {value} owner (registry a)
rootHasChildFrame {name} {key} {world} {error} {value} ne ke owner root comp a b checked =
  trans (cong (hasChildIn @{ne} {name} {key} {world} {error} {value} owner)
    (cong snapshotBindings (rootInsertSnapshot ne ke root comp a b OInsertTag checked))) Refl
