module DGamma.L2R62PhaseLifeZeroTerminal

import Data.List
import Data.Nat
import Control.Relation
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62PhasePreservingLifeStep
import DGamma.L2R62PhaseLifeIteration
import DGamma.L2R62PhaseLifeIterationBound

%default total
%unbound_implicits off

||| At zero full lifecycle debt no nonempty certified iteration starts.
||| This is terminality only for the strictly decreasing relation, not
||| a claim that the operational calculus has no enabled action.
export
0 phaseLifeZeroTerminal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {bad : name -> name -> Bool} ->
  {0 first, cut, oldEnd, newEnd : SystemState name key value world error} -> {0 oldRoster, newRoster : List name} ->
  {base : Transitions first cut} -> {old : EmptyLeafLife ne ke oldRoster cut oldEnd} ->
  {new : EmptyLeafLife ne ke newRoster cut newEnd} -> {0 count : Nat} ->
  (0 settled : lifeOrderDebt bad (nativeLifecycleOwners (appendTransitions base (leafLifeTrace ne ke old))) = 0) ->
  Not (PhaseLifeIteration ne ke bad base old new (S count))
phaseLifeZeroTerminal settled advancing = absurd (replace {p = LTE (S _)} settled (phaseLifeIterationBound advancing))
