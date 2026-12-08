module DGamma.CP5R216RightReleaseRanges

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableMappedOrderSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5R216NativeRelease
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 distinctMembersOrder : {a : Type} -> {x, y : a} -> {items : List a} ->
  Not (x = y) -> Elem x items -> Elem y items -> Either (BeforeIn x y items) (BeforeIn y x items)
distinctMembersOrder different Here Here = void (different Refl)
distinctMembersOrder different Here (There yAfter) = Left (BeforeHere yAfter)
distinctMembersOrder different (There xAfter) Here = Right (BeforeHere xAfter)
distinctMembersOrder different (There xAfter) (There yAfter) = case distinctMembersOrder different xAfter yAfter of
  Left before => Left (BeforeThere before)
  Right reverse => Right (BeforeThere reverse)
