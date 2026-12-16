module DGamma.L2R95NativeCheckedTargetValid

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R95TransferRegistryAcceptance

%default total
%unbound_implicits off

||| Read the checked target bit under the edge's own dictionaries, then
||| transfer only positive registry validity on that very target.
export
0 nativeCheckedTargetValid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {0 a, b : SystemState name key value world error} -> (edge : Transition a b) ->
  registryWellFormed @{ne} @{ke} b = True
nativeCheckedTargetValid ne ke {a} {b} (Fired sourceNe sourceKe op tag checked) =
  transferRegistryAcceptance sourceNe ne sourceKe ke b
    (checkedTransitionTargetValid (Fired {before = a} {afterState = b} sourceNe sourceKe op tag checked))
