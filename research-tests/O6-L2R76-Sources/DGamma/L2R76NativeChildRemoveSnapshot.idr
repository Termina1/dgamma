module DGamma.L2R76NativeChildRemoveSnapshot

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

%default total
%unbound_implicits off

||| Read the checked native effect of this actual Fired Remove. Name
||| operations agree pointwise with the fixture dictionary even when the
||| tape's own dictionary value is not known to be definitionally equal.
export
0 nativeChildRemoveSnapshot : {a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
  (0 label : transitionAction edge = ORemove 5) ->
  runtimeSnapshot b = MkRuntimeSnapshot (worldState a) (deleteEntries @{fst fixtureDictionaries} 5 (bindings (registry a)))
nativeChildRemoveSnapshot {a} {b} (Fired ne ke action tag ran) label =
  trans (nativeActionShapeSnapshot b checked (nativeRemoveShape ne ke 5 a b tag checked))
    (cong (MkRuntimeSnapshot (worldState a)) (fst (snd (natRegistryDecisionCoherence ne (fst fixtureDictionaries) 5
      (freshFiber (smallComponent False) (ChildOf 2)) (bindings (registry a))))))
  where
    0 checked : checkedApplyAction @{ne} @{ke} (ORemove 5) a = Just (tag, b)
    checked = replace {p = \op => checkedApplyAction @{ne} @{ke} op a = Just (tag, b)} label ran
