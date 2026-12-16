module DGamma.CP5L3R63OriginalRetainedRun

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61FoldPrefixPlan
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Run
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R63OriginalInventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce and interpret the physical inventory of one whole original.
||| The retained word runs on the effect projection from the actual origin;
||| its image is related to the actual endpoint, not a new physical tape.
public export
0 l3r63OriginalRetainedRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, last : SystemState name key value world error} -> (whole : Transitions first last) ->
  (0 empty : bindings (registry first) = []) -> (aligned : AlignedTransitions name key world error value nameEq keyEq whole) ->
  TraceIndependent name key world error value keyEq whole ->
  (retained : List (L3R61Forward whole) ** image : EffectState name key value world **
    (L3R62Inventory nameEq keyEq whole whole retained,
     L3R61Run whole retained (projectEffectState @{nameEq} first) image,
     EffectStateRelated keyEq image (projectEffectState @{nameEq} last)))
l3r63OriginalRetainedRun nameEq keyEq whole empty aligned independent =
  case l3r63OriginalInventory nameEq keyEq whole empty aligned independent of
    (retained ** final) => case l3r61FoldPrefixPlan empty aligned independent (prefixPlan final) of
      (image ** (runs, related)) => (retained ** image ** (final, runs, related))
