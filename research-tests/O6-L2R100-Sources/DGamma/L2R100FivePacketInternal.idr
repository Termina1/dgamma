module DGamma.L2R100FivePacketInternal

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R70ChildControlInternal
import DGamma.L2R70LifecycleInternal

%default total
%unbound_implicits off

||| Classify a literal five-edge packet. The two child controls require
||| actual source lookups; their action labels alone do not suffice.
export
0 fivePacketInternal : (observe : DecEq Nat) -> (child : Component Bool (\_ => Unit) Unit String) ->
  {0 a, b, c, d, e, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (born : Transition a b) -> (begin : Transition b c) -> (finish : Transition c d) ->
  (retire : Transition d e) -> (remove : Transition e z) ->
  (0 bornLabel : transitionAction born = OInsert 5 (ChildOf 2) child) ->
  (0 beginLabel : transitionAction begin = LBegin 2) ->
  (0 finishLabel : transitionAction finish = LAdvance 2) ->
  (0 retireLabel : transitionAction retire = ORetire 5) ->
  (0 removeLabel : transitionAction remove = ORemove 5) ->
  (0 atRetire : lookupFiber @{observe} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 5 (registry d) = Just (freshFiber child (ChildOf 2))) ->
  (0 atRemove : lookupFiber @{observe} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 5 (registry e) = Just (retireFiber (freshFiber child (ChildOf 2)))) ->
  NoRootOrchestration observe (MoreTransitions born (MoreTransitions begin (MoreTransitions finish
    (MoreTransitions retire (MoreTransitions remove NoTransitions)))))
fivePacketInternal observe child {a} born begin finish retire remove bornLabel beginLabel finishLabel retireLabel removeLabel atRetire atRemove =
  NoRootOrchestrationStep born _ (\external => absurd (trans (sym (rootInputHasNoPhaseOwner observe born external))
    (cong (phaseActionOwner observe a) bornLabel)))
    (NoRootOrchestrationStep begin _ (lifecycleInternal observe begin (trans (cong isLifecycleAction beginLabel) Refl))
      (NoRootOrchestrationStep finish _ (lifecycleInternal observe finish (trans (cong isLifecycleAction finishLabel) Refl))
        (NoRootOrchestrationStep retire _ (childControlInternal observe retire 5 2 (freshFiber child (ChildOf 2)) atRetire Refl (Left retireLabel))
          (NoRootOrchestrationStep remove NoTransitions
            (childControlInternal observe remove 5 2 (retireFiber (freshFiber child (ChildOf 2))) atRemove Refl (Right removeLabel))
            NoRootOrchestrationEnd))))
