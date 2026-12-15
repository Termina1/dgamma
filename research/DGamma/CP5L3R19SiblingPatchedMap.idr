module DGamma.CP5L3R19SiblingPatchedMap

import DGamma.CP3
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R19ClosedClaims
import DGamma.CP5L3R19ComposeRight
import DGamma.CP5L3R19RightPermutation
import DGamma.CP5L3R19SiblingPatchChecked
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Executable output for the checked {1,2} batch. The runtime directions
||| compose the input swap with the computed patch, not two literal `id`s.
public export
l3r19SiblingPatchedMap : NameBijection Nat
l3r19SiblingPatchedMap = l3r19ComposeRight (fst l3r7SiblingRenamings)
  (l3r19RightPermutation (the (DecEq Nat) %search) (fst l3r7SiblingRenamings) [(1, 1), (2, 2)] l3r19SiblingPatchChecked)
