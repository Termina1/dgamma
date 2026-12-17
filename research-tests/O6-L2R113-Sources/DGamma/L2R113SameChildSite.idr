module DGamma.L2R113SameChildSite

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R112NativeInput
import DGamma.L2R112ChildSite

%default total
%unbound_implicits off

||| Different readings of the same raw name on the same native input
||| must occupy the same ordinal. Parent and payload need not be compared.
export
0 sameChildSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (0 input : NativeInput initialName initialKey initial) -> {0 child : name} -> {0 j, k : Nat} ->
  (0 left : ChildSite (tape input) child j) -> (0 right : ChildSite (tape input) child k) -> j = k
sameChildSite input {child} (AtChildBirth lp lc lb lx) (AtChildBirth rp rc rb rx) =
  trans (sym lx) (trans (uniqueInsertionPosition (tapeUnique input) child lp rp lc rc lb rb) rx)
