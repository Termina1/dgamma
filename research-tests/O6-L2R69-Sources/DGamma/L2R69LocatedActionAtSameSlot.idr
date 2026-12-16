module DGamma.L2R69LocatedActionAtSameSlot

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R4OrdinalObservation
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Native action lookup is single-valued at a physical ordinal. This
||| establishes only the full action label, not equality of occurrence
||| records, source states, prefixes, transitions, or certificates.
export
0 locatedActionAtSameSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  {left, right : Action name key value world error} ->
  (known : LocatedActionOccurrence left run) -> (query : LocatedActionOccurrence right run) ->
  (0 same : locatedActionOrdinal query = locatedActionOrdinal known) -> right = left
locatedActionAtSameSlot {run} {right} known query same = justInjective
  (trans (sym (replace {p = \n => nativeActionAt run n = Just right} same (occurrenceObserved query)))
    (occurrenceObserved known))
