module DGamma.L2R91FixedViewsDecision

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91FixedFiberViewDecision

%default total
%unbound_implicits off

||| Run the same view-invariant fold on one target's ordered rows.
export
0 fixedViewsDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nl, nr : DecEq name) -> (kl, kr : DecEq key) ->
  (rows : List (Binding name (FiberAt name key value world error))) -> (cells : Registry name key value world error) ->
  viewsInvariant @{nl} @{kl} {name} {key} {world} {error} {value} rows cells =
  viewsInvariant @{nr} @{kr} {name} {key} {world} {error} {value} rows cells
fixedViewsDecision nl nr kl kr [] cells = Refl
fixedViewsDecision nl nr kl kr (Bind _ row :: rest) cells =
  cong2 (\a, b => a && b) (fixedFiberViewDecision nl nr kl kr row cells) (fixedViewsDecision nl nr kl kr rest cells)
