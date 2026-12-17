module DGamma.CP5L3R46ProviderWitness

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Read an actual entry responsible for a true declarative provider test.
||| This is an existence witness, not a selected runtime provider.
public export
0 l3r46ProviderWitness :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (candidate : name -> Bool) -> (wanted : key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  providerFromPredicate {value = value} {world = world} {error = error} @{nameEq} @{keyEq} wanted candidate entries = True ->
  (actor : name ** cell : Fiber name key value world error **
    ( Elem (Bind actor cell) entries,
      candidate actor = True,
      listMember @{keyEq} wanted (dependencies (componentProvisions (fiberComponent cell))) = True ))
l3r46ProviderWitness nameEq keyEq candidate wanted [] hit = case hit of Refl impossible
l3r46ProviderWitness {value} {world} {error} nameEq keyEq candidate wanted (Bind actor cell :: rest) hit =
  consume (candidate actor && listMember @{keyEq} wanted
    (dependencies (componentProvisions (fiberComponent cell)))) Refl hit
  where
    0 consume : (observed : Bool) ->
      (candidate actor && listMember @{keyEq} wanted
        (dependencies (componentProvisions (fiberComponent cell)))) = observed ->
      (observed || providerFromPredicate {value = value} {world = world} {error = error} @{nameEq} @{keyEq} wanted candidate rest) = True ->
      (selected : name ** provider : Fiber name key value world error **
        ( Elem (Bind selected provider) (Bind actor cell :: rest),
          candidate selected = True,
          listMember @{keyEq} wanted (dependencies (componentProvisions (fiberComponent provider))) = True ))
    consume True headHit _ = (actor ** cell **
      (Here, boolAndLeft _ _ headHit, boolAndRight _ _ headHit))
    consume False _ tailHit = case l3r46ProviderWitness {value} {world} {error} nameEq keyEq candidate wanted rest tailHit of
      (selected ** provider ** (member, supported, provision)) =>
        (selected ** provider ** (There member, supported, provision))
