module DGamma.L2R61ForeignDoubleWrite

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| Two native replacements of one owner leave a distinct lookup intact.
||| Both replacement keys stay present as edits; no same-row shadow law.
export
0 foreignDoubleWrite : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (selected, owner : name) -> (0 apart : Not (selected = owner)) ->
  (opened, finished : Fiber name key value world error) -> (cells : Registry name key value world error) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} selected
    (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} owner finished (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} owner opened cells)) =
  lookupFiber {name} {key} {world} {error} {value} @{ne} selected cells
foreignDoubleWrite ne selected owner apart opened finished cells = trans
  (lookupReplaceOther @{ne} selected owner apart finished (replaceBinding {key = name} {value = FiberAt name key value world error} @{ne} owner opened cells))
  (lookupReplaceOther @{ne} selected owner apart opened cells)
