module DGamma.CP5L3R9BirthSuffixReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat

%default total
%unbound_implicits off

||| Lift a relative readback from the birth's own suffix to the original
||| ordinal. The offset includes the actual Insert edge.
export
0 l3r9BirthSuffixReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component trace) -> (site : Nat) ->
  rawClosingActionAt name key world error value (S (registrationOrdinal birth) + site) trace =
    rawClosingActionAt name key world error value site (afterRegistration birth)
l3r9BirthSuffixReadback {name} {key} {world} {error} {value}
  (MkLocatedGeneratedRegistration before afterState prior step suffix action split) site =
  trans (cong (rawClosingActionAt name key world error value (S (transitionCount prior) + site)) (sym split))
    (skip prior step suffix site)
  where
    0 skip : {source, birthBefore, birthAfter, target : SystemState name key value world error} ->
      (earlier : Transitions source birthBefore) -> (birthStep : Transition birthBefore birthAfter) ->
      (later : Transitions birthAfter target) -> (j : Nat) ->
      rawClosingActionAt name key world error value (S (transitionCount earlier) + j)
        (appendTransitions earlier (MoreTransitions birthStep later)) = rawClosingActionAt name key world error value j later
    skip NoTransitions birthStep later j = Refl
    skip (MoreTransitions _ rest) birthStep later j = skip rest birthStep later j
