module DGamma.R254LifeByVerdict

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R254LifeBy
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Reflect both independent parts of the executable policy with the
||| exact positive or negative flag, using the supplied equality dictionary.
public export
0 r254LifeByVerdict :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (actor : name) -> (label : Action name key value world error) ->
  Either ((isLifecycleAction label = True, actionOwner label = actor), r254LifeBy eq actor label = True)
    ((isLifecycleAction label = True -> Not (actionOwner label = actor)), r254LifeBy eq actor label = False)
r254LifeByVerdict eq actor label = life (isLifecycleAction label) Refl
  where
    0 life : (seen : Bool) -> isLifecycleAction label = seen ->
      Either ((isLifecycleAction label = True, actionOwner label = actor), r254LifeBy eq actor label = True)
        ((isLifecycleAction label = True -> Not (actionOwner label = actor)), r254LifeBy eq actor label = False)
    life False exact = Right ((\claim, _ => uninhabited (trans (sym exact) claim)), rewrite exact in Refl)
    life True exact = owner (decEq @{eq} (actionOwner label) actor) Refl
      where
        0 owner : (seen : Dec (actionOwner label = actor)) -> decEq @{eq} (actionOwner label) actor = seen ->
          Either ((isLifecycleAction label = True, actionOwner label = actor), r254LifeBy eq actor label = True)
            ((isLifecycleAction label = True -> Not (actionOwner label = actor)), r254LifeBy eq actor label = False)
        owner (Yes same) found = Left ((exact, same), rewrite exact in rewrite found in Refl)
        owner (No distinct) found = Right ((\_ => distinct), rewrite exact in rewrite found in Refl)
