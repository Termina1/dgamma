module DGamma.L2R76Child5RemoveInternal

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage

%default total
%unbound_implicits off

||| Exclude a production external Root control by the actual ChildOf 2
||| source row. The same readback applies at each side of the swap.
export
0 child5RemoveInternal : {a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
  (0 label : transitionAction edge = ORemove 5) ->
  (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 5 (registry a) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) ->
  Not (RootOrchestrationStep (fst fixtureDictionaries) edge)
child5RemoveInternal {a} edge label found external = absurd
  (trans (sym (rootInputHasNoPhaseOwner (fst fixtureDictionaries) edge external)) owned)
  where
    0 owned : phaseActionOwner (fst fixtureDictionaries) a (transitionAction edge) = Just 2
    owned = rewrite label in rewrite found in Refl
