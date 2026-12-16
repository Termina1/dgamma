module DGamma.CP5L3R64MappedProjectedCut

import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Comparison between two projected cuts, in the supplied raw-name
||| coordinates. No equality of physical contexts or represented tables.
public export
record L3R64MappedProjectedCut
  {name, key, world : Type} {value : key -> Type}
  (raw : NameBijection name) (left, right : EffectState name key value world) where
  constructor MkL3R64MappedProjectedCut
  0 cutAmbient : effectAmbient left = effectAmbient right
  0 cutRows : (actor : name) ->
    bindings (effectTables left actor) = bindings (effectTables right (renameForward raw actor))
