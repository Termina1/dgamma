module DGamma.L2R70SupportedProvider

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| A genuinely supported present provider contributes its declared key
||| to the production support equation, wherever it occurs in the registry.
export
0 supportedProvider : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (supported : name -> Bool) -> (wanted : key) ->
  (rows : List (Binding name (FiberAt name key value world error))) ->
  (n : name) -> (cell : Fiber name key value world error) -> (0 at : Elem (Bind {key = name} {value = FiberAt name key value world error} n cell) rows) ->
  (0 active : supported n = True) -> (0 declares : listMember @{ke} wanted (dependencies (componentProvisions (fiberComponent cell))) = True) ->
  providerFromPredicate @{ne} @{ke} {value = value} {world = world} {error = error} wanted supported rows = True
supportedProvider ne ke supported wanted [] n cell at active declares = absurd at
supportedProvider ne ke supported wanted (_ :: rest) n cell Here active declares = rewrite active in rewrite declares in Refl
supportedProvider {value} {world} {error} ne ke supported wanted (Bind actor row :: rest) n cell (There later) active declares =
  rightTrue (supported actor && listMember @{ke} wanted (dependencies (componentProvisions (fiberComponent row))))
    (providerFromPredicate @{ne} @{ke} {value = value} {world = world} {error = error} wanted supported rest)
    (supportedProvider ne ke supported wanted rest n cell later active declares)
  where
    0 rightTrue : (l, r : Bool) -> (0 yes : r = True) -> l || r = True
    rightTrue False _ yes = yes
    rightTrue True _ _ = Refl
