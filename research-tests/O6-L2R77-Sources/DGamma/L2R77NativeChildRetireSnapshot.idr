module DGamma.L2R77NativeChildRetireSnapshot

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeControlShapes
import DGamma.L2R76NatRegistryDecisionCoherence
import DGamma.L2R76ResidentDecisionFrame

%default total
%unbound_implicits off

||| Read an actual Child5 retirement's ordered replacement from its own
||| guarded evaluator result. Only the name decisions, not evaluator
||| dictionary values, are transported to the fixture snapshot convention.
export
0 nativeChildRetireSnapshot : {a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
  (0 label : transitionAction edge = ORetire 5) ->
  (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 5 (registry a) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
  runtimeSnapshot b = MkRuntimeSnapshot (worldState a)
    (replaceEntries @{fst fixtureDictionaries} 5 (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) (bindings (registry a)))
nativeChildRetireSnapshot {a} {b} (Fired ne ke action tag ran) label found =
  trans (nativeActionShapeSnapshot b checked (nativeRetireShape ne ke 5
    (freshFiber (smallComponent False) (ChildOf 2)) a b tag seen checked))
    (cong (MkRuntimeSnapshot (worldState a)) (snd (snd (natRegistryDecisionCoherence ne (fst fixtureDictionaries) 5
      (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) (bindings (registry a))))))
  where
    0 checked : checkedApplyAction @{ne} @{ke} (ORetire 5) a = Just (tag, b)
    checked = replace {p = \op => checkedApplyAction @{ne} @{ke} op a = Just (tag, b)} label ran

    0 seen : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{ne} 5 (registry a) = Just (freshFiber (smallComponent False) (ChildOf 2))
    seen = trans (residentDecisionFrame ne (fst fixtureDictionaries) 5 (freshFiber (smallComponent False) (ChildOf 2)) a) found
