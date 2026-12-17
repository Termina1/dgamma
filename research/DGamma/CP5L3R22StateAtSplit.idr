module DGamma.CP5L3R22StateAtSplit

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R22StateAt

%default total
%unbound_implicits off

||| The literal split of a tape yields its middle system at the prefix
||| length. Comparing such readbacks needs no uniqueness of raw occurrences.
public export
0 l3r22StateAtSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, middle, finalState : SystemState name key value world error} ->
  (prior : Transitions initial middle) -> (later : Transitions middle finalState) ->
  l3r22StateAt (transitionCount prior) (appendTransitions prior later) = Just middle
l3r22StateAtSplit NoTransitions later = Refl
l3r22StateAtSplit (MoreTransitions _ rest) later = l3r22StateAtSplit rest later
