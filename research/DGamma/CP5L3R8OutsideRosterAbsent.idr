module DGamma.CP5L3R8OutsideRosterAbsent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6PresentRegistryKey
import DGamma.CP5L3R8EndpointRoster
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Outside the native finite roster both original lookups are absent.
||| The right lookup uses the actual forward image with its inverse law.
export
0 l3r8OutsideRosterAbsent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (renaming : NameBijection name) ->
  (leftEnd, rightEnd : SystemState name key value world error) -> (actor : name) ->
  (0 outside : Not (Elem actor (l3r8EndpointRoster renaming leftEnd rightEnd))) ->
  ( lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry leftEnd) = Nothing,
    lookupFiber {name} {key} {value} {world} {error} @{nameEq} (renameForward renaming actor) (registry rightEnd) = Nothing)
l3r8OutsideRosterAbsent {name} {key} {world} {error} {value} nameEq renaming leftEnd rightEnd actor outside =
  ( absent leftEnd actor (\member => outside (appendLeft member (map (renameBackward renaming) (bindingKeys (bindings (registry rightEnd))))))
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry leftEnd)) Refl,
    absent rightEnd (renameForward renaming actor) (\member => outside (appendRight (bindingKeys (bindings (registry leftEnd)))
      (replace {p = \n => Elem n (map (renameBackward renaming) (bindingKeys (bindings (registry rightEnd))))}
        (renameLeftInverse renaming actor) (elemMap (renameBackward renaming) member))))
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (renameForward renaming actor) (registry rightEnd)) Refl)
  where
    0 appendLeft : {selected : name} -> {xs : List name} -> Elem selected xs -> (ys : List name) -> Elem selected (xs ++ ys)
    appendLeft Here _ = Here
    appendLeft (There later) ys = There (appendLeft later ys)

    0 appendRight : {selected : name} -> {ys : List name} -> (xs : List name) -> Elem selected ys -> Elem selected (xs ++ ys)
    appendRight [] present = present
    appendRight (_ :: rest) present = There (appendRight rest present)

    0 absent : (state : SystemState name key value world error) -> (selected : name) ->
      (0 outsideKeys : Not (Elem selected (bindingKeys (bindings (registry state))))) ->
      (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry state) = observed -> lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry state) = Nothing
    absent state selected outsideKeys Nothing exact = exact
    absent state selected outsideKeys (Just fiber) exact = void (outsideKeys (l3r6PresentRegistryKey nameEq state selected fiber exact))
