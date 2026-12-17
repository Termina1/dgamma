module DGamma.L2R78Child5RetiredAtNativeEdge

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R72CheckedRetiredRow
import DGamma.L2R76ResidentDecisionFrame

%default total
%unbound_implicits off

||| Read the retired child at this actual Retire target using the edge's
||| own evaluator. Point lookup, not dictionary identity, is transported.
export
0 child5RetiredAtNativeEdge :
  {a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
  (0 label : transitionAction edge = ORetire 5) -> (0 rule : transitionTag edge = ORetireTag) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry a) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
  lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry b) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))
child5RetiredAtNativeEdge {a} {b} (Fired ne ke op tag checked) label rule found = trans
  (residentDecisionFrame (fst fixtureDictionaries) ne 5 (retireFiber (freshFiber (smallComponent False) (ChildOf 2))) b)
  (checkedRetiredRow ne ke 5 a b (freshFiber (smallComponent False) (ChildOf 2))
    (trans (residentDecisionFrame ne (fst fixtureDictionaries) 5 (freshFiber (smallComponent False) (ChildOf 2)) a) found)
    (trans (replace {p = \action => checkedApplyAction @{ne} @{ke} action a = Just (tag, b)} label checked)
      (cong (\tagSeen => Just (tagSeen, b)) rule)))
