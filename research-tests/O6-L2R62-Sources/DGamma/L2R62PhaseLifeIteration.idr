module DGamma.L2R62PhaseLifeIteration

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import DGamma.L2R62PhasePreservingLifeStep

%default total
%unbound_implicits off

||| Finite chain of decreasing certified steps over the same base. Adjacent
||| nodes share the literal middle continuation, not a continuation with
||| an equal score or a merely equal list of owners.
public export
data PhaseLifeIteration : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (inverted : name -> name -> Bool) ->
  {0 first, cut : SystemState name key value world error} -> (base : Transitions first cut) ->
  {0 oldRoster, newRoster : List name} -> {0 oldEnd, newEnd : SystemState name key value world error} ->
  EmptyLeafLife ne ke oldRoster cut oldEnd -> EmptyLeafLife ne ke newRoster cut newEnd -> Nat -> Type where
  PhaseLifeDone : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {bad : name -> name -> Bool} ->
    {0 first, cut, end : SystemState name key value world error} -> {0 roster : List name} ->
    {base : Transitions first cut} -> {life : EmptyLeafLife ne ke roster cut end} ->
    PhaseLifeIteration ne ke bad base life life 0
  PhaseLifeStep : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {bad : name -> name -> Bool} ->
    {0 first, cut, oldEnd, middleEnd, finalEnd : SystemState name key value world error} ->
    {0 oldRoster, middleRoster, finalRoster : List name} -> {base : Transitions first cut} ->
    {old : EmptyLeafLife ne ke oldRoster cut oldEnd} -> {middle : EmptyLeafLife ne ke middleRoster cut middleEnd} ->
    {final : EmptyLeafLife ne ke finalRoster cut finalEnd} -> {0 count : Nat} ->
    (0 step : PhasePreservingLifeStep ne ke bad base old middle) ->
    PhaseLifeIteration ne ke bad base middle final count -> PhaseLifeIteration ne ke bad base old final (S count)
