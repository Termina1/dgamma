module DGamma.R266CoreSites

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R266OccursOffset

%default total
%unbound_implicits off

||| Pair each still-unprocessed *source* occurrence with the corresponding
||| physical slot of a current tape. In particular, equal labels do not
||| identify two different occurrences of the same request.
public export
record R266CoreSites
  {name, key, world, error : Type} {value : key -> Type}
  {first, bound, initial, final : SystemState name key value world error}
  (core : Transitions first bound) (tape : Transitions initial final) (start : Nat) where
  constructor MkR266CoreSites
  0 readCoreSite : {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (occ : OccursIn edge core) ->
    R239MeasuredSite (transitionAction edge) (transitionTag edge) (start + r266OccursOffset occ) tape
