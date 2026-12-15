module DGamma.CP5L3R42ProjectedRootLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R42RootCellFields
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A present root projection is decoded at the actual lookup. A generated
||| cell cannot witness it, even if its payload and bit happen to agree.
public export
0 l3r42ProjectedRootLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (state : SystemState name key value world error) -> (actor : name) ->
  (component : Component key value world error) -> (bit : Bool) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state)) = Just (component, bit) ->
  (cell : Fiber name key value world error **
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state) = Just cell,
     fiberParent cell = Root, fiberComponent cell = component, retired cell = bit))
l3r42ProjectedRootLookup {name} {key} {world} {error} {value} nameEq state actor component bit =
  observe (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state)) Refl
  where
    0 observe : (seen : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state) = seen ->
      l3r42RootProjection seen = Just (component, bit) ->
      (cell : Fiber name key value world error **
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state) = Just cell,
         fiberParent cell = Root, fiberComponent cell = component, retired cell = bit))
    observe Nothing _ same = case same of Refl impossible
    observe (Just (MkFiber _ (ChildOf _) _ _ _)) _ same = case same of Refl impossible
    observe (Just (MkFiber payload Root flag table lifecycle)) exact same =
      (MkFiber payload Root flag table lifecycle ** (exact, Refl,
        cong fst (justInjective same), cong snd (justInjective same)))
