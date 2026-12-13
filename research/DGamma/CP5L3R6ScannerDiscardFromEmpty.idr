module DGamma.CP5L3R6ScannerDiscardFromEmpty

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6DiscardOriginFold
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5RegistrationParentBirthSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original empty-start scanner no discarded or activation member
||| can be inherited. Recover a real origin at the designated output stamp.
export
0 l3r6ScannerDiscardFromEmpty :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> {finalIndex : RegistrationIndexState name} ->
  L3R6DiscardSideScan nameEq Z (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) whole finalIndex ->
  (stamp : RegistrationGeneration name) -> (0 member : Elem stamp (indexedDeletedGenerations finalIndex)) ->
  L3R6ScannerDiscardOrigin name key world error value nameEq whole Z whole stamp
l3r6ScannerDiscardFromEmpty {name} nameEq whole scan stamp member =
  case l3r6DiscardOriginFold nameEq whole Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) whole scan
    (\action, occurrence => occurrence) (\action, occurrence => Refl)
    (MkRegistrationIndexBirths (\selected, generation, absent => absurd absent)
      (\selected, activation, absent => absurd absent)) stamp member of
    Left absent => absurd absent
    Right origin => origin
