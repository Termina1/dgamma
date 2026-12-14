module DGamma.L2R61LeafLifeValidity

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Fold the checked preservation facts of the exact native life pairs.
export
0 leafLifeValidity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 start, end : SystemState name key value world error} ->
  (run : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster start end) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} start = True) ->
  registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} end = True
leafLifeValidity ne ke LeafLifeDone valid = valid
leafLifeValidity ne ke (LeafLifeThen {opened} {finished} actor began ended rest) _ =
  leafLifeValidity ne ke rest (checkedActionTargetValid ne ke (LAdvance actor) opened finished LFinishTag ended)
