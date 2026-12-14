module DGamma.R245OwnedKeyInResolution

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read a concrete requested key for which the real resolver chose owner.
||| `viewContains` is inspected only on the actually returned view.
public export
0 r245OwnedKeyInResolution :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (fibers : Registry name key value world error) -> (owner : name) -> (view : View name deps) ->
  resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps fibers = Just view ->
  viewContains @{nameEq} owner view = True ->
  (wanted : key ** (Elem wanted deps, providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted fibers = Just owner))
r245OwnedKeyInResolution nameEq keyEq [] fibers owner EmptyView resolved contains = case contains of Refl impossible
r245OwnedKeyInResolution {name} {key} {world} {error} {value}
  nameEq keyEq (wanted :: deps) fibers owner view resolved contains =
  observe (providerOf @{nameEq} @{keyEq} wanted fibers) Refl (resolveView @{nameEq} @{keyEq} deps fibers) Refl
  where
    0 locate : (provider : name) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted fibers = Just provider ->
      (rest : View name deps) ->
      resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps fibers = Just rest ->
      (comparison : Dec (owner = provider)) -> (decEq @{nameEq} owner provider = comparison) ->
      viewContains @{nameEq} owner (ProviderView {k = wanted} provider rest) = True ->
      (asked : key ** (Elem asked (wanted :: deps), providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} asked fibers = Just owner))
    locate _ headFound rest tailFound (Yes Refl) exact present = (wanted ** (Here, headFound))
    locate provider headFound rest tailFound (No distinct) exact present =
      case r245OwnedKeyInResolution nameEq keyEq deps fibers owner rest tailFound
        (trans (sym (the (viewContains @{nameEq} owner (ProviderView {k = wanted} provider rest) =
          viewContains @{nameEq} owner rest) (rewrite exact in Refl))) present) of
        (asked ** (inside, found)) => (asked ** (There inside, found))

    0 observe : (headResult : Maybe name) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted fibers = headResult ->
      (tailResult : Maybe (View name deps)) ->
      resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps fibers = tailResult ->
      (asked : key ** (Elem asked (wanted :: deps), providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} asked fibers = Just owner))
    observe Nothing headFound _ _ = void (nothingIsNotJust
      (trans (sym (the (resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (wanted :: deps) fibers = Nothing) (rewrite headFound in Refl))) resolved))
    observe (Just provider) headFound Nothing tailFound = void (nothingIsNotJust
      (trans (sym (the (resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (wanted :: deps) fibers = Nothing) (rewrite headFound in rewrite tailFound in Refl))) resolved))
    observe (Just provider) headFound (Just rest) tailFound =
      locate provider headFound rest tailFound (decEq @{nameEq} owner provider) Refl
        (trans (cong (viewContains @{nameEq} owner)
          (justInjective (trans (sym (the (resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
            (wanted :: deps) fibers = Just (ProviderView provider rest)) (rewrite headFound in rewrite tailFound in Refl))) resolved))) contains)
