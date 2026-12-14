module DGamma.CP5L3R8PairedDiscardControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Pairing is justified by two actual present rows at the accepted raw
||| coordinates, not by simultaneously descending two historical witnesses.
public export
record L3R8PairedDiscardControl
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name)
  (leftEnd, rightEnd : SystemState name key value world error)
  (renaming : NameBijection name) (stampL, stampR : RegistrationGeneration name) where
  constructor MkL3R8PairedDiscardControl
  pairedDiscardLeft : Fiber name key value world error
  pairedDiscardRight : Fiber name key value world error
  0 pairedDiscardLeftFound : lookupFiber @{nameEq} (generationName stampL) (registry leftEnd) = Just pairedDiscardLeft
  0 pairedDiscardRightFound : lookupFiber @{nameEq} (generationName stampR) (registry rightEnd) = Just pairedDiscardRight
  0 pairedDiscardCoordinate : renameForward renaming (generationName stampL) = generationName stampR
  0 pairedDiscardRelation : FiberRelatedBy renaming pairedDiscardLeft pairedDiscardRight
