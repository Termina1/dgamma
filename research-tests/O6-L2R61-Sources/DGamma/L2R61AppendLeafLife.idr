module DGamma.L2R61AppendLeafLife

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Compose checked abutting lifecycle parts. No action is re-created;
||| the original native checks still own each intermediate state.
export
0 appendLeafLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {0 before, after : List name} ->
  {0 start, middle, end : SystemState name key value world error} ->
  EmptyLeafLife ne ke before start middle -> EmptyLeafLife ne ke after middle end ->
  EmptyLeafLife ne ke (before ++ after) start end
appendLeafLife LeafLifeDone tail = tail
appendLeafLife (LeafLifeThen actor began finished rest) tail =
  LeafLifeThen actor began finished (appendLeafLife rest tail)
