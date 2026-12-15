module DGamma.R264AppendResidueHit

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262ExteriorViolation

%default total
%unbound_implicits off

||| Appending an original bundle after a core hit preserves the same
||| first hit and every preceding skip, now with the full native rest.
public export
0 r264AppendResidueHit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, boundary, final : SystemState name key value world error} ->
  {core : Transitions first boundary} -> (bundle : Transitions boundary final) ->
  R262ExteriorViolation owner core -> R262ExteriorViolation owner (appendTransitions core bundle)
r264AppendResidueHit bundle (R262ExteriorHere edge rest life owned) =
  R262ExteriorHere edge (appendTransitions rest bundle) life owned
r264AppendResidueHit bundle (R262ExteriorLater edge rest skip later) =
  R262ExteriorLater edge (appendTransitions rest bundle) skip (r264AppendResidueHit bundle later)
