module DGamma.L2R61MoveCheckedHostLife

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R35LeafSuffix
import DGamma.L2R61OwnedHostLife
import DGamma.L2R61RunHostLifeExchange
import DGamma.L2R61LeafLifeDeterministic

%default total
%unbound_implicits off

||| Move one already checked pair of lives. The reference-order host run
||| reconciles with the supplied native tape by deterministic checked
||| actions. The alternative order is produced, not supplied.
export
0 moveCheckedHostLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {left, right : name} -> {ambient : world} ->
  (ours : OwnedHostLife {name} {key} {world} {error} {value} ne ke left ambient) ->
  (theirs : OwnedHostLife {name} {key} {world} {error} {value} ne ke right ambient) ->
  (cells : Registry name key value world error) -> (0 apart : Not (left = right)) ->
  (0 readLeft : lookupFiber {name} {key} {world} {error} {value} @{ne} left cells = Just (hostInitial ours)) ->
  (0 readRight : lookupFiber {name} {key} {world} {error} {value} @{ne} right cells = Just (hostInitial theirs)) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke}
    (MkSystemState {name} {key} {world} {error} {value} ambient cells) = True) ->
  {0 oldEnd : SystemState name key value world error} ->
  (old : EmptyLeafLife {name} {key} {world} {error} {value} ne ke [left,right] (MkSystemState ambient cells) oldEnd) ->
  (newEnd : SystemState name key value world error **
    (EmptyLeafLife {name} {key} {world} {error} {value} ne ke [right,left] (MkSystemState ambient cells) newEnd,
     runtimeSnapshot oldEnd = runtimeSnapshot newEnd))
moveCheckedHostLife {ne} {ke} ours theirs cells apart readLeft readRight valid old =
  case runHostLifeExchange ours theirs cells apart readLeft readRight valid of
    (rebuilt ** new ** (rebuiltLife, newLife, exact)) =>
      (new ** (newLife, trans (cong runtimeSnapshot (leafLifeDeterministic ne ke old rebuiltLife Refl)) exact))
