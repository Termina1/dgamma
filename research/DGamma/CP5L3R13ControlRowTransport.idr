module DGamma.CP5L3R13ControlRowTransport

import DGamma.CP3
import Data.List.Elem

%default total
%unbound_implicits off

||| Pair just the selected physical row, retaining both kind and ordinal.
||| No equality between whole mapped lists is required.
public export
L3R13ControlRowTransport : {name : Type} ->
  (RegistrationGeneration name -> RegistrationGeneration name) ->
  (left, right : List (Nat, Bool, RegistrationGeneration name)) -> Type
L3R13ControlRowTransport stampMap left right =
  (row : (Nat, Bool, RegistrationGeneration name)) -> Elem row left ->
  Elem (fst row, fst (snd row), stampMap (snd (snd row))) right
