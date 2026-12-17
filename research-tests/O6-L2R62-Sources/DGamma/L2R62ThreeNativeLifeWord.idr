module DGamma.L2R62ThreeNativeLifeWord

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R62ThreePhysicalPairs

%default total
%unbound_implicits off

||| Validate the full native lifecycle word of the physical telescope.
||| No owner or edge may disappear in the count.
export
0 threeNativeLifeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {a, b, c : name} ->
  {0 first, last : SystemState name key value world error} -> {0 tape : Transitions first last} ->
  ThreePhysicalPairs ne ke a b c tape -> nativeLifecycleOwners tape = [a,a,b,b,c,c]
threeNativeLifeWord {name} {key} {world} {error} {value} physical = trans
  (cong (nativeLifecycleOwners {name} {key} {world} {error} {value}) (allPhysical physical)) Refl
