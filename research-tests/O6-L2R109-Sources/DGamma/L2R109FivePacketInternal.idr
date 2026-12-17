module DGamma.L2R109FivePacketInternal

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
0 fivePacketInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (observe : DecEq name) -> (owner, child : name) -> (comp : Component key value world error) ->
  {0 a, b, c, d, e, z : SystemState name key value world error} ->
  (born : Transition a b) -> (begin : Transition b c) -> (finish : Transition c d) ->
  (retire : Transition d e) -> (remove : Transition e z) ->
  (0 bornLabel : transitionAction born = OInsert child (ChildOf owner) comp) ->
  (0 beginLabel : transitionAction begin = LBegin owner) ->
  (0 finishLabel : transitionAction finish = LAdvance owner) ->
  (0 retireLabel : transitionAction retire = ORetire child) ->
  (0 removeLabel : transitionAction remove = ORemove child) ->
  (0 atRetire : lookupFiber @{observe} {name} {key} {world} {error}
    {value} child (registry d) = Just (freshFiber comp (ChildOf owner))) ->
  (0 atRemove : lookupFiber @{observe} {name} {key} {world} {error}
    {value} child (registry e) = Just (retireFiber (freshFiber comp (ChildOf owner)))) ->
  NoRootOrchestration observe (MoreTransitions born (MoreTransitions begin (MoreTransitions finish
    (MoreTransitions retire (MoreTransitions remove NoTransitions)))))
fivePacketInternal observe owner child comp {a} born begin finish retire remove bornLabel beginLabel finishLabel retireLabel removeLabel atRetire atRemove =
  NoRootOrchestrationStep born _ (\external => absurd (trans (sym (rootInputHasNoPhaseOwner observe born external))
    (cong (phaseActionOwner observe a) bornLabel)))
    (NoRootOrchestrationStep begin _ (lifecycleInternal observe begin (trans (cong isLifecycleAction beginLabel) Refl))
      (NoRootOrchestrationStep finish _ (lifecycleInternal observe finish (trans (cong isLifecycleAction finishLabel) Refl))
        (NoRootOrchestrationStep retire _ (childControlInternal observe retire child owner (freshFiber comp (ChildOf owner)) atRetire Refl (Left retireLabel))
          (NoRootOrchestrationStep remove NoTransitions
            (childControlInternal observe remove child owner (retireFiber (freshFiber comp (ChildOf owner))) atRemove Refl (Right removeLabel))
            NoRootOrchestrationEnd))))
