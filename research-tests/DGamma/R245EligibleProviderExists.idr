module DGamma.R245EligibleProviderExists

import DGamma.Calculus
import DGamma.Coeffects
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| An installed eligible row guarantees an actual resolver result, although
||| the first eligible provider in the table need not be that row's owner.
public export
0 r245EligibleProviderExists :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (wanted : key) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (provider : name) -> (fiber : Fiber name key value world error) ->
  Elem (Bind {value = FiberAt name key value world error} provider fiber) entries ->
  (isActive (fiberLifecycle fiber) && memberKey @{keyEq} {value = value} wanted (ownedValues (fiberTable fiber))) = True ->
  (chosen : name ** providerIn @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted entries = Just chosen)
r245EligibleProviderExists nameEq keyEq wanted (Bind provider fiber :: rest) _ _ Here eligible =
  (provider ** rewrite eligible in Refl)
r245EligibleProviderExists {name} {key} {world} {error} {value}
  nameEq keyEq wanted (Bind current row :: rest) provider fiber (There rowLater) eligible =
  consume (isActive (fiberLifecycle row) && memberKey @{keyEq} wanted (ownedValues (fiberTable row))) Refl
  where
    0 consume : (observed : Bool) ->
      (isActive (fiberLifecycle row) && memberKey @{keyEq} wanted (ownedValues (fiberTable row))) = observed ->
      (chosen : name ** providerIn @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        wanted (Bind current row :: rest) = Just chosen)
    consume True exact = (current ** rewrite exact in Refl)
    consume False exact =
      case r245EligibleProviderExists nameEq keyEq wanted rest provider fiber rowLater eligible of
        (chosen ** found) => (chosen ** rewrite exact in found)
