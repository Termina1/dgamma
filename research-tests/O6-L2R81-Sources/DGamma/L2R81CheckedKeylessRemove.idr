module DGamma.L2R81CheckedKeylessRemove

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| The actual Remove's source supplies the retired Child5 row. The scanner
||| rejects because that row's declaration is empty, for every seed.
export
0 checkedKeylessRemove :
  {a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
  (0 label : transitionAction edge = ORemove 5) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 5 (registry a) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) ->
  (seed : Component Bool (\_ => Unit) Unit String) ->
  ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) seed a (transitionAction edge) = False
checkedKeylessRemove {a} edge label found seed = rewrite label in rewrite found in Refl
