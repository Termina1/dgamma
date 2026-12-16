module DGamma.CP5L3R42ApplyRootEdit

import DGamma.CP5L3R42MarkRetired
import DGamma.CP5L3R42RootEdit

%default total
%unbound_implicits off

||| The birth callback attaches the new slot identity when needed. It
||| receives no old entry; Remove drops it, and Retire does not rerun it.
public export
l3r42ApplyRootEdit : {component, payload : Type} ->
  (component -> payload) -> L3R42RootEdit component -> Maybe (payload, Bool) -> Maybe (payload, Bool)
l3r42ApplyRootEdit _ KeepRoot old = old
l3r42ApplyRootEdit birth (InsertRoot component) _ = Just (birth component, False)
l3r42ApplyRootEdit _ RetireRoot old = l3r42MarkRetired old
l3r42ApplyRootEdit _ RemoveRoot _ = Nothing
