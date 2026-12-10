module DGamma.L2R35LeafSuffix

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native pairs, one successful Begin/Finish for each named actor in order.
||| The checks carry the same explicit dictionaries; the intermediate cuts
||| are not prescribed by an equality between proof-bearing registries.
public export
data EmptyLeafLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> List name -> SystemState name key value world error ->
  SystemState name key value world error -> Type where
  LeafLifeDone : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} ->
    {0 current : SystemState name key value world error} -> EmptyLeafLife ne ke [] current current
  LeafLifeThen : {name, key, world, error : Type} -> {value : key -> Type} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 later : List name} ->
    {0 before, opened, finished, end : SystemState name key value world error} ->
    (actor : name) ->
    (0 beginChecked : checkedApplyAction @{ne} @{ke} (LBegin actor) before = Just (LBeginTag, opened)) ->
    (0 finishChecked : checkedApplyAction @{ne} @{ke} (LAdvance actor) opened = Just (LFinishTag, finished)) ->
    EmptyLeafLife ne ke later finished end -> EmptyLeafLife ne ke (actor :: later) before end
