module DGamma.L2R91AcceptedChainsAtTarget

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91ReadAcceptedParentPath
import DGamma.L2R91CheckAcceptedParentPath

%default total
%unbound_implicits off

||| Decompose the native target's accepted chain fold. For every actual
||| row, read one finite path and consume it on the identical registry.
export
0 acceptedChainsAtTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  (left, right : DecEq name) -> (fuel : Nat) ->
  (rows : List (Binding name (FiberAt name key value world error))) ->
  (cells : Registry name key value world error) ->
  (0 accepted : chainsInvariant @{left} {name} {key} {world} {error} {value} fuel rows cells = True) ->
  chainsInvariant @{right} {name} {key} {world} {error} {value} fuel rows cells = True
acceptedChainsAtTarget left right fuel [] cells _ = Refl
acceptedChainsAtTarget {name} {key} {world} {error} {value} left right fuel (Bind owner _ :: rest) cells accepted =
  case split (parentChainInvariant @{left} {name} {key} {world} {error} {value} fuel [owner] owner cells)
      (chainsInvariant @{left} {name} {key} {world} {error} {value} fuel rest cells) accepted of
    (walk, remaining) =>
      cong2 (\a, b => a && b)
        (checkAcceptedParentPath {name} {key} {world} {error} {value} left right cells {fuel} {seen = [owner]} {current = owner}
          (readAcceptedParentPath {name} {key} {world} {error} {value} left cells fuel [owner] owner walk))
        (acceptedChainsAtTarget left right fuel rest cells remaining)
  where
    0 split : (a, b : Bool) -> (0 both : (a && b) = True) -> (a = True, b = True)
    split True _ both = (Refl, both)
    split False _ both = void (absurd both)
