module DGamma.R273PendingFailure

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R262ExteriorViolation
import DGamma.R247InspectOwnerCore
import DGamma.R273UninstalledAt

%default total
%unbound_implicits off

||| First rejected constitutive field of the pre-pending candidate. The
||| last case records the exact core inspector result; it is not
||| a completeness theorem for arbitrary forced-suffix partitions.
public export
0 R273PendingFailure : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {initial, pre, opened, stop, final : SystemState name key value world error} ->
  Transitions initial pre -> Transitions opened stop -> Transitions stop final -> Type
R273PendingFailure {final} nameEq owner before body after =
  Either (R262ExteriorViolation owner before)
    (Either (R262ExteriorViolation owner after)
      (Either (R273UninstalledAt nameEq owner body)
        (Either (supportedActiveAt @{nameEq} owner final = False)
          (r247InspectOwnerCore nameEq owner body = Nothing))))
