module DGamma.CP5L3R6CatalogImagePreservesYieldRank

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual rank read at each native yield is a necessary catalog-image
||| invariant. A rank difference, unlike a bare tag difference, is decisive.
export
0 l3r6CatalogImagePreservesYieldRank :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {leftParent, rightParent : name} -> {leftComponent, rightComponent : Component key value world error} ->
  {leftState, rightState : SystemState name key value world error} ->
  (leftYield : ParentRegistrationYield protocol nameEq leftParent leftComponent leftState) ->
  (rightYield : ParentRegistrationYield protocol nameEq rightParent rightComponent rightState) ->
  (0 sameImages : registrationCatalog protocol (yieldTag leftYield) = registrationCatalog protocol (yieldTag rightYield)) ->
  childRegistrationRank leftYield = childRegistrationRank rightYield
l3r6CatalogImagePreservesYieldRank protocol nameEq leftYield rightYield sameImages =
  justInjective (trans (sym (childRanked leftYield))
    (trans (cong (registrationRank protocol)
      (justInjective (trans (sym (catalogYieldsComponent leftYield)) (trans sameImages (catalogYieldsComponent rightYield)))))
      (childRanked rightYield)))
