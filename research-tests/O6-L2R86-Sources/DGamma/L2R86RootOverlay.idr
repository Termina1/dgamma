module DGamma.L2R86RootOverlay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings

%default total
%unbound_implicits off

||| Pure ordered-row observation of adding an inactive Root. No registry
||| certificate, validity or transition is claimed by this operation.
public export
rootOverlay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (root : name) -> (comp : Component key value world error) ->
  RuntimeSnapshot name key world error value -> RuntimeSnapshot name key world error value
rootOverlay root comp (MkRuntimeSnapshot ambient entries) =
  MkRuntimeSnapshot ambient (Bind root (freshFiber comp Root) :: entries)
