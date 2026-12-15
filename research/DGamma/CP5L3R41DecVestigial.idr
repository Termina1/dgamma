module DGamma.CP5L3R41DecVestigial

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25RejectVestigial
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a real registry hit and its actual current stamp. The negative
||| case refutes the full CP3 packet, not just retirement or discard alone.
public export
0 l3r41DecVestigial :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {end : SystemState name key value world error} ->
  {live : GenerationEnvironment name} -> {deleted : List (RegistrationGeneration name)} ->
  (actor : name) -> (stamp : RegistrationGeneration name) -> lookupCurrentGeneration @{nameEq} actor live = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry end) = Just cell ->
  Dec (VestigialEndpointGeneration name key world error value nameEq keyEq live deleted actor end)
l3r41DecVestigial {name} {key} {world} {error} {value} {nameEq} {keyEq} {end} {live} {deleted} actor stamp current cell found =
  case isElem @{%search} stamp deleted of
    No retained => No (l3r25RejectVestigial current retained)
    Yes discarded => case decEq @{%search} (retired cell) True of
      No liveBit => No (\packet => liveBit (trans (sym (cong retired (sameCell packet))) (vestigialRetired packet)))
      Yes retiredBit => case decClean (fiberLifecycle cell) of
        No dirty => No (\packet => dirty (replace {p = \row => fiberLifecycle row = Inactive Nothing}
          (sameCell packet) (vestigialInactiveClean packet)))
        Yes clean => case decEmpty (bindings (ownedValues (fiberTable cell))) of
          No nonempty => No (\packet => nonempty (trans
            (sym (cong (\row => bindings (ownedValues (fiberTable row))) (sameCell packet))) (vestigialInstalledKeysEmpty packet)))
          Yes empty => case decEq @{%search} (hasChild @{nameEq} actor (registry end)) False of
            No childful => No (\packet => childful (vestigialHasNoChild packet))
            Yes childless => case decEq @{%search} (isSupported @{nameEq} @{keyEq} actor end) False of
              No supported => No (\packet => supported (vestigialUnsupported packet))
              Yes unsupported => Yes (MkVestigialEndpointGeneration stamp current discarded cell found
                retiredBit clean empty childless unsupported)
  where
    0 sameCell : (packet : VestigialEndpointGeneration name key world error value nameEq keyEq live deleted actor end) ->
      vestigialFiber packet = cell
    sameCell packet = justInjective (trans (sym (vestigialFiberPresent packet)) found)

    0 decClean : {deps : List key} -> {provides : CoeffectSpec key} ->
      (observed : Lifecycle key value world error name deps provides) -> Dec (observed = Inactive Nothing)
    decClean (Inactive Nothing) = Yes Refl
    decClean (Inactive (Just _)) = No (\Refl impossible)
    decClean (Reloading _ _ _) = No (\Refl impossible)
    decClean (Active _ _) = No (\Refl impossible)
    decClean (Unloading _ _ _) = No (\Refl impossible)

    0 decEmpty : {a : Type} -> (observed : List a) -> Dec (observed = [])
    decEmpty [] = Yes Refl
    decEmpty (_ :: _) = No (\Refl impossible)
