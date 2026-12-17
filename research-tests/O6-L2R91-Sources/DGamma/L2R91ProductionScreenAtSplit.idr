module DGamma.L2R91ProductionScreenAtSplit

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32ProductionCut

%default total
%unbound_implicits off

||| Drop exactly the physical prefix of the production availability tape.
||| Offset zero then reads the actual suffix, including its initial state.
export
0 productionScreenAtSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, middle, last : SystemState name key value world error} ->
  (pre : Transitions first middle) -> (tail : Transitions middle last) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp
    (transitionCount pre) (productionTape (appendTransitions pre tail)) =
  DGamma.CP3.rootCutCompatible name key world error value ne ke comp 0 (productionTape tail)
productionScreenAtSplit ne ke comp NoTransitions tail = Refl
productionScreenAtSplit ne ke comp (MoreTransitions step rest) tail =
  productionScreenAtSplit ne ke comp rest tail
