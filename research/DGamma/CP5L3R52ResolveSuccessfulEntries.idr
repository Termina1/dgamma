module DGamma.CP5L3R52ResolveSuccessfulEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift matching successful dependent lookups to an intact capability
||| vector, without identifying providers, their rows, or the two states.
public export
0 l3r52ResolveSuccessfulEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (left, right : SystemState name key value world error) ->
  (viewL, viewR : View name deps) ->
  ((wanted : key) -> (position : Elem wanted deps) -> (provided : value wanted **
    ( providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt viewL position) wanted left = Just provided,
      providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt viewR position) wanted right = Just provided ))) ->
  (capability : DepValues key value deps **
    ( resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewL (registry left) = Just capability,
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps viewR (registry right) = Just capability ))
l3r52ResolveSuccessfulEntries nameEq keyEq [] left right EmptyView EmptyView entries =
  (NoDepValues ** (Refl, Refl))
l3r52ResolveSuccessfulEntries nameEq keyEq (wanted :: deps) left right
    (ProviderView pL vL) (ProviderView pR vR) entries =
  case entries wanted Here of
    (provided ** (hitL, hitR)) =>
      case l3r52ResolveSuccessfulEntries nameEq keyEq deps left right vL vR (\k, later => entries k (There later)) of
        (tailValues ** (tailL, tailR)) =>
          (OneDepValue provided tailValues ** (rewrite hitL in rewrite tailL in Refl, rewrite hitR in rewrite tailR in Refl))
