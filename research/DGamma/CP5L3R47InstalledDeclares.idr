module DGamma.CP5L3R47InstalledDeclares

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership in the actual owned table entails a literal declared key.
public export
0 l3r47InstalledDeclares :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (wanted : key) ->
  (cell : Fiber name key value world error) ->
  memberKey @{keyEq} wanted (ownedValues (fiberTable cell)) = True ->
  Elem wanted (dependencies (componentProvisions (fiberComponent cell)))
l3r47InstalledDeclares keyEq wanted cell installed =
  ownedSound (fiberTable cell) wanted
    (memberKeyTrueElemOpenAnchor keyEq wanted (ownedValues (fiberTable cell)) installed)
