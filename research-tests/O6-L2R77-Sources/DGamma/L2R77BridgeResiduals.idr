module DGamma.L2R77BridgeResiduals

import Data.DPair
import DGamma.Calculus

%default total
%unbound_implicits off

||| Lift one actual link of the native spine across two already established
||| residual identities. This does not identify whole dependent cuts.
export
0 bridgeResiduals : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, last : SystemState name key value world error} ->
  (step : Transition a b) -> (tail : Transitions b last) ->
  (early, late : (mid : SystemState name key value world error ** Transitions mid last)) ->
  (0 isEarly : early = (a ** MoreTransitions step tail)) ->
  (0 isLate : late = (b ** tail)) ->
  (edge : Transition (fst early) (fst late) ** snd early = MoreTransitions edge (snd late))
bridgeResiduals {a} {b} {last} step tail early late isEarly isLate =
  replace {p = \e => (edge : Transition (fst e) (fst late) ** snd e = MoreTransitions edge (snd late))}
    (sym isEarly)
    (replace {p = \l => (edge : Transition a (fst l) ** MoreTransitions step tail = MoreTransitions edge (snd l))}
      (sym isLate) (step ** Refl))
