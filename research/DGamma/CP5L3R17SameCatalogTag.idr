module DGamma.CP5L3R17SameCatalogTag

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Equal tags fix the entire child component in a common protocol.
||| They say nothing about equality of slots, openings, or birth occurrences.
public export
0 l3r17SameCatalogTag :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} ->
  {parentL, parentR : name} -> {left, right : Component key value world error} ->
  {beforeL, beforeR : SystemState name key value world error} ->
  (leftYield : ParentRegistrationYield protocol nameEq parentL left beforeL) ->
  (rightYield : ParentRegistrationYield protocol nameEq parentR right beforeR) ->
  yieldTag leftYield = yieldTag rightYield -> left = right
l3r17SameCatalogTag {protocol} leftYield rightYield sameTag =
  justInjective (trans (sym (catalogYieldsComponent leftYield))
    (trans (cong (registrationCatalog protocol) sameTag) (catalogYieldsComponent rightYield)))
