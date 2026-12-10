module DGamma.L2R37LeafValid

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the monitor from the exact successful Finish edge of a singleton
||| checked suffix, including at the independently reached BA endpoint.
export
0 singletonLeafValid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 actor : name} ->
  {0 start, end : SystemState name key value world error} ->
  EmptyLeafLife {name} {key} {world} {error} {value} ne ke [actor] start end ->
  registryWellFormed @{ne} @{ke} end = True
singletonLeafValid ne ke (LeafLifeThen {opened} {finished} actor begins closes LeafLifeDone) =
  checkedActionTargetValid ne ke (LAdvance actor) opened finished LFinishTag closes
