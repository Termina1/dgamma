module DGamma.CP5L3R13EmptySupportOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r13EmptySupportOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (state : SystemState name key value world error) ->
  (0 unsupported : (actor : name) -> isSupported @{nameEq} @{keyEq} actor state = False) ->
  LinearizesSupport name key world error value nameEq keyEq state []
l3r13EmptySupportOrder nameEq keyEq state unsupported =
  MkLinearizesSupport UniqueNil
    (\actor, member => absurd member)
    (\actor, claimed => void (falseTrue (trans (sym (unsupported actor)) claimed)))
    (\lower, upper, path, lowerIn, upperIn => absurd lowerIn)
  where
    0 falseTrue : False = True -> Void
    falseTrue Refl impossible
