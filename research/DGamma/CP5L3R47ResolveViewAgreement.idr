module DGamma.CP5L3R47ResolveViewAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R47RenameView
import DGamma.CP5L3R47RenameViewPrepend
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift provider selection through resolveView on the same literal key list.
||| No provider order other than that list is compared; a failed head or tail
||| remains a failed resolution, not a match of two putative views.
public export
0 l3r47ResolveViewAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (raw : NameBijection name) ->
  (left, right : Registry name key value world error) ->
  ((wanted : key) -> map (renameForward raw)
    (providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted left) =
    providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted right) ->
  (deps : List key) ->
  map (l3r47RenameView raw) (resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps left) =
    resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps right
l3r47ResolveViewAgreement nameEq keyEq raw left right providers [] = Refl
l3r47ResolveViewAgreement {name} {value} {world} {error} nameEq keyEq raw left right providers (wanted :: deps) =
  consume (providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted left) Refl (providers wanted)
  where
    0 consume : (selected : Maybe name) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted left = selected ->
      map (renameForward raw) selected =
        providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted right ->
      map (l3r47RenameView raw) (resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} (wanted :: deps) left) =
        resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} (wanted :: deps) right
    consume Nothing readL selectR = rewrite readL in rewrite sym selectR in Refl
    consume (Just actor) readL selectR = rewrite readL in rewrite sym selectR in
      trans (l3r47RenameViewPrepend raw wanted actor (resolveView @{nameEq} @{keyEq} {value = value} {world = world} {error = error} deps left))
        (cong (map (ProviderView {k = wanted} (renameForward raw actor)))
          (l3r47ResolveViewAgreement nameEq keyEq raw left right providers deps))
