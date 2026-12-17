module DGamma.R261EmbedAdvancePrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R240ActualOutcome
import DGamma.R259PhysicalWord
import DGamma.R261AdvancePrefix

%default total
%unbound_implicits off

||| Embed each consumed body head at its absolute native ordinal. Both
||| the remainder of the body and the outside suffix stay on the tape.
public export
0 r261EmbedAdvancePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {initial, first, final, end : SystemState name key value world error} ->
  (whole : Transitions initial end) -> (front : Transitions initial first) ->
  {body : Transitions first final} -> (tail : Transitions final end) ->
  appendTransitions front (appendTransitions body tail) = whole ->
  (at : Nat) -> transitionCount front = at ->
  {word : List (Action name key value world error, RuleTag)} ->
  R261AdvancePrefix owner body word -> R259PhysicalWord whole at word
r261EmbedAdvancePrefix whole front tail exact at measured (R261PrefixFinish edge rest request rule) =
  R259PhysicalCons (r240MeasureLabelled whole front edge (appendTransitions rest tail) exact request rule measured)
    R259PhysicalNil
r261EmbedAdvancePrefix whole front tail exact at measured (R261PrefixIter edge rest request rule later) =
  R259PhysicalCons (r240MeasureLabelled whole front edge (appendTransitions rest tail) exact request rule measured)
    (r261EmbedAdvancePrefix whole (appendTransitions front (MoreTransitions edge NoTransitions)) tail
      (trans (appendTransitionsAssociative front (MoreTransitions edge NoTransitions) (appendTransitions rest tail)) exact)
      (S at) (trans (transitionPrefixLength front edge) (cong S measured)) later)
