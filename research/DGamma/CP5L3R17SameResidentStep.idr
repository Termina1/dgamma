module DGamma.CP5L3R17SameResidentStep

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedOwn
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One registry update cannot swap out a resident generation. A fresh own
||| insertion contradicts the source read; an own deletion contradicts the
||| target read. Retirement and lifecycle replacements keep the static fields.
public export
0 l3r17SameResidentStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected, actor : name) ->
  (source, target : Registry name key value world error) ->
  RegistryLocalUpdate name key world error value nameEq actor source target ->
  (prior, next : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected source = Just prior ->
  lookupFiber @{nameEq} selected target = Just next ->
  (fiberComponent next = fiberComponent prior, fiberParent next = fiberParent prior)
l3r17SameResidentStep {name} {key} {world} {error} {value}
  nameEq selected actor source target update prior next beforeFound afterFound =
    case decEq @{nameEq} selected actor of
      No other =>
        case justInjective (trans (sym afterFound) (trans
          (registryLocalUpdateForeign nameEq selected actor other source update) beforeFound)) of
            Refl => (Refl, Refl)
      Yes same => own target update
        (trans (sym (cong (\n => lookupFiber @{nameEq} n source) same)) beforeFound)
        (trans (sym (cong (\n => lookupFiber @{nameEq} n target) same)) afterFound)
  where
    0 own : (destination : Registry name key value world error) ->
      RegistryLocalUpdate name key world error value nameEq actor source destination ->
      lookupFiber @{nameEq} actor source = Just prior -> lookupFiber @{nameEq} actor destination = Just next ->
      (fiberComponent next = fiberComponent prior, fiberParent next = fiberParent prior)
    own _ (LocalInsert _ absent) from _ = void (nothingIsNotJust (trans (sym absent) from))
    own _ (LocalReplace new {oldFiber} {oldFound} {staticComponent} {staticParent}) from to =
      case justInjective (trans (sym oldFound) from) of
        Refl => case justInjective (trans (sym (lookupReplacedFiber @{nameEq} actor oldFiber new source oldFound)) to) of
          Refl => (staticComponent, staticParent)
    own _ LocalDelete _ to = void (nothingIsNotJust (trans (sym (lookupDeleteSelf @{nameEq} actor source)) to))
