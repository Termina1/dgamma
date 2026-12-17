module DGamma.R247KeepBeforeTerminal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19PhysicalOriginSpike

%default total
%unbound_implicits off

||| Drop only the final cell. The selected native edge and its coordinate
||| are retained, provided its actual label cannot label that last cell.
public export
0 r247KeepBeforeTerminal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, end, before, afterState : SystemState name key value world error} ->
  (prior : Transitions first cut) -> (terminal : Transition cut end) ->
  {edge : Transition before afterState} -> {position : Nat} ->
  Not (transitionAction edge = transitionAction terminal) ->
  O19PhysicalAt edge position (appendTransitions prior (MoreTransitions terminal NoTransitions)) ->
  O19PhysicalAt edge position prior
r247KeepBeforeTerminal NoTransitions terminal different PhysicalHead = void (different Refl)
r247KeepBeforeTerminal NoTransitions terminal different (PhysicalTail there) = case there of _ impossible
r247KeepBeforeTerminal (MoreTransitions _ rest) terminal different PhysicalHead = PhysicalHead
r247KeepBeforeTerminal (MoreTransitions _ rest) terminal different (PhysicalTail there) =
  PhysicalTail (r247KeepBeforeTerminal rest terminal different there)
