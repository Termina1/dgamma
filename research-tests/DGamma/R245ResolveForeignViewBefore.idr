module DGamma.R245ResolveForeignViewBefore

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R245ForeignProviderBefore
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful resolution after one local update pulls back to success
||| before it if the actual resolved view does not name the updating owner.
||| No equality between the two selected views is needed or asserted.
public export
0 r245ResolveForeignViewBefore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (before, afterState : SystemState name key value world error) -> (actor : name) ->
  SystemLocalUpdate name key world error value nameEq actor before afterState ->
  (view : View name deps) ->
  resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    deps (registry afterState) = Just view ->
  viewContains @{nameEq} actor view = False ->
  (earlier : View name deps ** resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    deps (registry before) = Just earlier)
r245ResolveForeignViewBefore nameEq keyEq [] before afterState actor update EmptyView resolved excluded =
  (EmptyView ** Refl)
r245ResolveForeignViewBefore {name} {key} {world} {error} {value}
  nameEq keyEq (wanted :: deps) before afterState actor update view resolved excluded =
  observe (providerOf @{nameEq} @{keyEq} wanted (registry afterState)) Refl
    (resolveView @{nameEq} @{keyEq} deps (registry afterState)) Refl
  where
    0 advance : (provider : name) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry afterState) = Just provider ->
      (rest : View name deps) ->
      resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps (registry afterState) = Just rest ->
      (choice : Dec (actor = provider)) -> decEq @{nameEq} actor provider = choice ->
      viewContains @{nameEq} actor (ProviderView {k = wanted} provider rest) = False ->
      (earlier : View name (wanted :: deps) ** resolveView @{nameEq} @{keyEq}
        {value = value} {world = world} {error = error} (wanted :: deps) (registry before) = Just earlier)
    advance _ headFound rest tailFound (Yes Refl) same excludes =
      case trans (sym (the (viewContains @{nameEq} actor (ProviderView {k = wanted} actor rest) = True)
        (rewrite same in Refl))) excludes of Refl impossible
    advance provider headFound rest tailFound (No distinct) same excludes =
      case r245ForeignProviderBefore nameEq keyEq wanted provider before afterState actor update
        (\equal => distinct (sym equal)) headFound of
        (earlierProvider ** earlyHead) =>
          case r245ResolveForeignViewBefore nameEq keyEq deps before afterState actor update rest tailFound
            (trans (sym (the (viewContains @{nameEq} actor (ProviderView {k = wanted} provider rest) =
              viewContains @{nameEq} actor rest) (rewrite same in Refl))) excludes) of
            (earlierRest ** earlyTail) =>
              (ProviderView earlierProvider earlierRest ** rewrite earlyHead in rewrite earlyTail in Refl)

    0 observe : (headResult : Maybe name) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry afterState) = headResult ->
      (tailResult : Maybe (View name deps)) ->
      resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps (registry afterState) = tailResult ->
      (earlier : View name (wanted :: deps) ** resolveView @{nameEq} @{keyEq}
        {value = value} {world = world} {error = error} (wanted :: deps) (registry before) = Just earlier)
    observe Nothing headFound _ _ = void (nothingIsNotJust
      (trans (sym (the (resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (wanted :: deps) (registry afterState) = Nothing) (rewrite headFound in Refl))) resolved))
    observe (Just provider) headFound Nothing tailFound = void (nothingIsNotJust
      (trans (sym (the (resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (wanted :: deps) (registry afterState) = Nothing) (rewrite headFound in rewrite tailFound in Refl))) resolved))
    observe (Just provider) headFound (Just rest) tailFound =
      advance provider headFound rest tailFound (decEq @{nameEq} actor provider) Refl
        (trans (cong (viewContains @{nameEq} actor)
          (justInjective (trans (sym (the (resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
            (wanted :: deps) (registry afterState) = Just (ProviderView provider rest))
            (rewrite headFound in rewrite tailFound in Refl))) resolved))) excluded)
