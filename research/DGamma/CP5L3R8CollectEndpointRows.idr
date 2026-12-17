module DGamma.CP5L3R8CollectEndpointRows

import Data.List.Elem
import Data.List.Quantifiers

%default total
%unbound_implicits off

||| Collect row proofs over the finite original roster. A checked conflict
||| outranks an unresolved row: even after finding an open row, inspect the
||| later coordinates for an actual refutation. No omitted row is accepted.
export
0 l3r8CollectEndpointRows :
  {name : Type} -> {row, unresolved : name -> Type} -> {global : Type} ->
  (roster : List name) ->
  (choose : (actor : name) -> Either (row actor) (Either (Not global) (unresolved actor))) ->
  Either (All row roster) (Either (Not global) (actor : name ** (Elem actor roster, unresolved actor)))
l3r8CollectEndpointRows [] choose = Left []
l3r8CollectEndpointRows (actor :: rest) choose = case choose actor of
  Left proved => case l3r8CollectEndpointRows rest choose of
    Left suffix => Left (proved :: suffix)
    Right (Left false) => Right (Left false)
    Right (Right (other ** (present, blocked))) => Right (Right (other ** (There present, blocked)))
  Right (Left false) => Right (Left false)
  Right (Right blocked) => case l3r8CollectEndpointRows rest choose of
    Right (Left false) => Right (Left false)
    _ => Right (Right (actor ** (Here, blocked)))
