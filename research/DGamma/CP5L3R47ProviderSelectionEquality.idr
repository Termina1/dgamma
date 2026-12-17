module DGamma.CP5L3R47ProviderSelectionEquality

import DGamma.CP3
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Read both actual optional scan results. A right-only hit would give a
||| left preimage hit; if the left scan succeeds the forward law fixes it.
public export
0 l3r47ProviderSelectionEquality :
  {name : Type} -> (raw : NameBijection name) -> (left, right : Maybe name) ->
  ((actor : name) -> left = Just actor -> right = Just (renameForward raw actor)) ->
  ((actor : name) -> right = Just actor -> left = Just (renameBackward raw actor)) ->
  map (renameForward raw) left = right
l3r47ProviderSelectionEquality raw (Just actor) _ forward _ = sym (forward actor Refl)
l3r47ProviderSelectionEquality _ Nothing Nothing _ _ = Refl
l3r47ProviderSelectionEquality _ Nothing (Just actor) _ backward = void (nothingIsNotJust (backward actor Refl))
