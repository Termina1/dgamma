module DGamma.L2R62PhasePreservingLifeStep

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R62LifeOrderDebt

%default total
%unbound_implicits off

||| One certified step between actual lifecycle continuations, carrying
||| all declared forced phases and a strictly decreasing full-word score.
||| No arbitrary tape pair is admitted by a comparison of their scores.
public export
record PhasePreservingLifeStep {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (inverted : name -> name -> Bool)
  {first, cut, oldEnd, newEnd : SystemState name key value world error}
  (base : Transitions first cut) {0 oldRoster, newRoster : List name}
  (old : EmptyLeafLife ne ke oldRoster cut oldEnd) (new : EmptyLeafLife ne ke newRoster cut newEnd) where
  constructor MkPhasePreservingLifeStep
  0 stepPhases : CheckedPhasedLifeMotion ne ke base old new
  0 stepDecreases : LT
    (lifeOrderDebt inverted (nativeLifecycleOwners (appendTransitions base (leafLifeTrace ne ke new))))
    (lifeOrderDebt inverted (nativeLifecycleOwners (appendTransitions base (leafLifeTrace ne ke old))))
