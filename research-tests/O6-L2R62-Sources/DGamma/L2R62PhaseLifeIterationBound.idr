module DGamma.L2R62PhaseLifeIterationBound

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

%default total
%unbound_implicits off

||| Every certified chain consumes at least one unit of whole-word debt
||| per native exchange. At zero, a nonempty such chain is impossible.
export
0 phaseLifeIterationBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {bad : name -> name -> Bool} ->
  {0 first, cut, oldEnd, newEnd : SystemState name key value world error} -> {0 oldRoster, newRoster : List name} ->
  {base : Transitions first cut} -> {old : EmptyLeafLife ne ke oldRoster cut oldEnd} ->
  {new : EmptyLeafLife ne ke newRoster cut newEnd} -> {0 count : Nat} ->
  PhaseLifeIteration ne ke bad base old new count ->
  LTE (count + lifeOrderDebt bad (nativeLifecycleOwners (appendTransitions base (leafLifeTrace ne ke new))))
    (lifeOrderDebt bad (nativeLifecycleOwners (appendTransitions base (leafLifeTrace ne ke old))))
phaseLifeIterationBound PhaseLifeDone = reflexive
phaseLifeIterationBound (PhaseLifeStep first rest) =
  transitive (LTESucc (phaseLifeIterationBound rest)) (stepDecreases first)
