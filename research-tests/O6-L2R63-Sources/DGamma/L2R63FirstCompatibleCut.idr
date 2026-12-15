module DGamma.L2R63FirstCompatibleCut

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| Executable earliest compatible-cut selector on the actual prefix
||| of a named birth. Uses the production declaration/barrier predicate;
||| it proposes a position, not a relocated checked execution.
public export
firstCompatibleCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (component : Component key value world error) ->
  {0 first, last : SystemState name key value world error} -> {0 tape : Transitions first last} ->
  AvailabilityTrace name key world error value tape -> Maybe Nat
firstCompatibleCut {name} {key} {world} {error} {value} ne ke component (AvailabilityEnd state) =
  if rootDeclaredProvisionsFree name key world error value ke component state then Just 0 else Nothing
firstCompatibleCut {name} {key} {world} {error} {value} ne ke component (AvailabilityStep state edge rest tail) =
  if rootCutCompatible name key world error value ne ke component 0 (AvailabilityStep state edge rest tail)
    then Just 0
    else map S (firstCompatibleCut ne ke component tail)
