module DGamma.L2R77NativeWidthTwo

import Data.DPair
import Data.Nat
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Expose the two native indexed edges of a tape of length two, with
||| no claim about their requests or the intermediate state's contents.
export
0 nativeWidthTwo : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (run : Transitions first last) ->
  (0 width : transitionCount run = 2) ->
  (mid : SystemState name key value world error **
    (one : Transition first mid ** (two : Transition mid last ** run = MoreTransitions one (MoreTransitions two NoTransitions))))
nativeWidthTwo NoTransitions Refl impossible
nativeWidthTwo (MoreTransitions _ NoTransitions) Refl impossible
nativeWidthTwo (MoreTransitions {middle} one (MoreTransitions two NoTransitions)) _ = (middle ** (one ** (two ** Refl)))
nativeWidthTwo (MoreTransitions _ (MoreTransitions _ (MoreTransitions _ _))) Refl impossible
