module DGamma.R254LifeBy

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Label-only policy. A child birth is not a lifecycle hit for its parent
||| or for its own raw name.
public export
r254LifeBy : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> Action name key value world error -> Bool
r254LifeBy eq actor action = isLifecycleAction action && isYes (decEq @{eq} (actionOwner action) actor)
