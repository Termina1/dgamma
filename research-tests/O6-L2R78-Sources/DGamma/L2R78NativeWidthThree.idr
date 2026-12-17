module DGamma.L2R78NativeWidthThree

import Data.DPair
import Data.Nat
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Expose three native indexed edges before reading their labels or tags.
export
0 nativeWidthThree : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (run : Transitions first last) ->
  (0 width : transitionCount run = 3) ->
  (mid : SystemState name key value world error **
    (later : SystemState name key value world error **
      (one : Transition first mid ** (two : Transition mid later **
        (three : Transition later last ** run = MoreTransitions one (MoreTransitions two (MoreTransitions three NoTransitions)))))))
nativeWidthThree NoTransitions Refl impossible
nativeWidthThree (MoreTransitions _ NoTransitions) Refl impossible
nativeWidthThree (MoreTransitions _ (MoreTransitions _ NoTransitions)) Refl impossible
nativeWidthThree (MoreTransitions {middle = oneEnd} one (MoreTransitions {middle = twoEnd} two (MoreTransitions three NoTransitions))) _ =
  (oneEnd ** (twoEnd ** (one ** (two ** (three ** Refl)))))
nativeWidthThree (MoreTransitions _ (MoreTransitions _ (MoreTransitions _ (MoreTransitions _ _)))) Refl impossible
