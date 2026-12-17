module DGamma.CP5L3R13UseObservedControlRows

import DGamma.CP3
import DGamma.CP5L3R13ControlRowTransport
import Data.List.Elem

%default total
%unbound_implicits off

public export
0 l3r13UseObservedControlRows : {name : Type} ->
  {actualL, actualR, seenL, seenR : List (Nat, Bool, RegistrationGeneration name)} ->
  {stampMap : RegistrationGeneration name -> RegistrationGeneration name} ->
  (0 earlier : actualL = seenL) -> (0 later : actualR = seenR) ->
  L3R13ControlRowTransport stampMap seenL seenR -> L3R13ControlRowTransport stampMap actualL actualR
l3r13UseObservedControlRows Refl Refl pairRow = pairRow
