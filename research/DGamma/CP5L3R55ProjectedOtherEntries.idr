module DGamma.CP5L3R55ProjectedOtherEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R51ProjectionDecEq
import DGamma.CP5L3R54ForeignOwnEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A physical edge edits no other provider's binding list. The edge's
||| dictionaries govern the step; callers may fix their own projection.
public export
0 l3r55ProjectedOtherEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (provider : name) ->
  {before, afterState : SystemState name key value world error} ->
  (edge : Transition before afterState) ->
  Not (provider = actionOwner (transitionAction edge)) ->
  bindings (effectTables (projectEffectState @{nameEq} before) provider) =
  bindings (effectTables (projectEffectState @{nameEq} afterState) provider)
l3r55ProjectedOtherEntries nameEq keyEq provider {before} {afterState}
    (Fired edgeNameEq edgeKeyEq action tag checked) distinct =
  trans (tablesExact (l3r51ProjectionDecEq keyEq nameEq edgeNameEq before) provider)
    (trans (l3r54ForeignOwnEntries edgeNameEq edgeKeyEq provider action tag checked distinct)
      (tablesExact (l3r51ProjectionDecEq keyEq edgeNameEq nameEq afterState) provider))
