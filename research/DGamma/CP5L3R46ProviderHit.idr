module DGamma.CP5L3R46ProviderHit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Any matching entry makes the provider test true, regardless of its position.
public export
0 l3r46ProviderHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (candidate : name -> Bool) -> (wanted : key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  Elem (Bind actor cell) entries -> candidate actor = True ->
  listMember @{keyEq} wanted (dependencies (componentProvisions (fiberComponent cell))) = True ->
  providerFromPredicate {value = value} {world = world} {error = error}
    @{nameEq} @{keyEq} wanted candidate entries = True
l3r46ProviderHit nameEq keyEq candidate wanted (Bind _ _ :: _) actor cell Here supported provision =
  rewrite supported in rewrite provision in Refl
l3r46ProviderHit {value} {world} {error} nameEq keyEq candidate wanted (Bind current observed :: rest)
    actor cell (There later) supported provision =
  fromTail
    (candidate current && listMember @{keyEq} wanted (dependencies (componentProvisions (fiberComponent observed))))
    (providerFromPredicate {value = value} {world = world} {error = error} @{nameEq} @{keyEq} wanted candidate rest)
    (l3r46ProviderHit nameEq keyEq candidate wanted rest actor cell later supported provision)
  where
    0 fromTail : (head, tail : Bool) -> tail = True -> (head || tail) = True
    fromTail False _ hit = hit
    fromTail True _ _ = Refl
