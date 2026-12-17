module DGamma.R245ForeignProviderBefore

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.R245EligibleProviderExists
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A provider genuinely selected after a checked local update was already
||| eligible before the update if it was not the actor's own binding.
public export
0 r245ForeignProviderBefore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (wanted : key) -> (provider : name) ->
  (before, afterState : SystemState name key value world error) -> (actor : name) ->
  SystemLocalUpdate name key world error value nameEq actor before afterState ->
  Not (provider = actor) ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    wanted (registry afterState) = Just provider ->
  (chosen : name ** providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    wanted (registry before) = Just chosen)
r245ForeignProviderBefore {name} {key} {world} {error} {value}
  nameEq keyEq wanted provider before afterState actor update distinct selected =
  transport (providerOfSound nameEq keyEq wanted provider (registry afterState) selected)
  where
    0 transport : ProviderOfSound name key world error value nameEq keyEq wanted provider (registry afterState) ->
      (chosen : name ** providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        wanted (registry before) = Just chosen)
    transport (MkProviderOfSound fiber found active _ hasValue) =
      r245EligibleProviderExists nameEq keyEq wanted (registryFibers (registry before)) provider fiber
        (lookupEntryElemOpenAnchor nameEq provider (registryFibers (registry before)) fiber
          (lookupFiberEntries nameEq provider fiber (registry before)
            (trans (sym (systemLocalUpdateForeign nameEq provider actor distinct before afterState update)) found)))
        (rewrite active in
          replace {p = \available => isJust available = True}
            (the (valueFromProvider @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
              provider wanted (registry afterState) = lookupBinding @{keyEq} wanted (ownedValues (fiberTable fiber)))
              (rewrite found in Refl)) hasValue)
