module DGamma.CP5L3R23DispositionForOrigin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23BirthDisposition
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a generated origin has a registration disposition. External root
||| insertions are not turned into retained events, even when still live.
public export
L3R23DispositionForOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) ->
  (events : List (RegistrationEvent name key world error value)) ->
  (child : name) -> (site : Nat) -> Component key value world error -> Parent name -> Type
L3R23DispositionForOrigin nameEq whole events child site component Root = ()
L3R23DispositionForOrigin nameEq whole events child site component (ChildOf parent) =
  L3R23BirthDisposition nameEq whole events child parent component site
