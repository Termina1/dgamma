module DGamma.R213LocalRowMaps

import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| On arbitrary effect origins, a defined map changes only the actor's row,
||| with an endomorphism that reads only that row, and preserves ambient world.
||| Preserve complete exact rows here (not merely their ordered bindings).
public export
record TotalRowMap (name, key, world : Type) (value : key -> Type)
  (actor : name) (runtime : PartialEffectMap name key value world) where
  constructor MkTotalRowMap
  rowAction : CoeffectContext key value -> CoeffectContext key value
  0 rowResult : (origin : EffectState name key value world) ->
    (output : EffectState name key value world **
      (runtime origin = Just output,
       effectAmbient output = effectAmbient origin,
       effectTables output actor = rowAction (effectTables origin actor),
       (other : name) -> Not (other = actor) -> effectTables output other = effectTables origin other))
