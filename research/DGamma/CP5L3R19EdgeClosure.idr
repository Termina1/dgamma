module DGamma.CP5L3R19EdgeClosure

import DGamma.CP3
import Data.List.Elem

%default total
%unbound_implicits off

||| Membership in the two finite right-coordinate sets is checked in both
||| directions. Protected names (e.g. live roots) are not touched on the
||| left, or at either right coordinate. This is purely a finite raw table
||| check; whose names are protected is explicit input to the checker.
public export
record L3R19EdgeClosure (old : NameBijection Nat) (protectLeft, protectRight : Nat -> Bool)
  (batch : List (Nat, Nat)) (edge : (Nat, Nat)) where
  constructor MkL3R19EdgeClosure
  0 sourceAllowed : protectLeft (fst edge) = False
  0 oldImageAllowed : protectRight (renameForward old (fst edge)) = False
  0 targetAllowed : protectRight (snd edge) = False
  0 coveredOldImage : (cover : (Nat, Nat) ** (Elem cover batch, snd cover = renameForward old (fst edge)))
  0 coveredNewImage : (cover : (Nat, Nat) ** (Elem cover batch, renameForward old (fst cover) = snd edge))
