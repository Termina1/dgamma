module DGamma.CP5L3R14CatalogRank

import DGamma.Calculus
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature

%default total
%unbound_implicits off

||| Follow a listed tag to the rank of the actual catalog component.
public export
l3r14CatalogRank : {world, error : Type} -> {value : Void -> Type} ->
  List (List (Maybe Nat), Nat) -> (Nat -> Maybe (Component Void value world error)) ->
  Maybe Nat -> Maybe Nat
l3r14CatalogRank rows catalog Nothing = Nothing
l3r14CatalogRank rows catalog (Just tag) =
  case catalog tag of
    Nothing => Nothing
    Just child => l3r14SignatureRank rows (l3r14TagSignature child)
