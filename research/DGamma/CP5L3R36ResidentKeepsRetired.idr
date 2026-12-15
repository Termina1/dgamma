module DGamma.CP5L3R36ResidentKeepsRetired

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedOwn
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A single checked registry frame cannot unretire an uninterrupted
||| resident. Own insertion would have no prior cell, own deletion no next
||| cell; foreign updates preserve it and both replacement modes keep True.
public export
0 l3r36ResidentKeepsRetired :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected, actor : name) ->
  (source, target : Registry name key value world error) ->
  RegistryLocalUpdate name key world error value nameEq actor source target ->
  (prior, next : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected source = Just prior ->
  lookupFiber @{nameEq} selected target = Just next ->
  retired prior = True -> retired next = True
l3r36ResidentKeepsRetired nameEq selected actor source target update prior next beforeFound afterFound wasRetired =
  case decEq @{nameEq} selected actor of
    No foreign => trans (cong retired (justInjective (trans (sym afterFound)
      (trans (registryLocalUpdateForeign nameEq selected actor foreign source update) beforeFound)))) wasRetired
    Yes same => own target update
      (trans (sym (cong (\n => lookupFiber @{nameEq} n source) same)) beforeFound)
      (trans (sym (cong (\n => lookupFiber @{nameEq} n target) same)) afterFound)
  where
    0 own : (destination : Registry name key value world error) ->
      RegistryLocalUpdate name key world error value nameEq actor source destination ->
      lookupFiber @{nameEq} actor source = Just prior ->
      lookupFiber @{nameEq} actor destination = Just next -> retired next = True
    own _ (LocalInsert _ absent) from _ = void (nothingIsNotJust (trans (sym absent) from))
    own _ LocalDelete _ to = void (nothingIsNotJust (trans (sym (lookupDeleteSelf @{nameEq} actor source)) to))
    own _ (LocalReplace new {oldFiber} {oldFound} {retirementUpdate = RetirementStable stable}) from to =
      trans (cong retired (justInjective (trans (sym to) (lookupReplacedFiber @{nameEq} actor oldFiber new source oldFound))))
        (trans stable (trans (cong retired (justInjective (trans (sym oldFound) from))) wasRetired))
    own _ (LocalReplace new {oldFiber} {oldFound} {retirementUpdate = RetirementApplied applied}) _ to =
      trans (cong retired (justInjective (trans (sym to) (lookupReplacedFiber @{nameEq} actor oldFiber new source oldFound)))) applied
