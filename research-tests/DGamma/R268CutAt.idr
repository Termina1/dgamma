module DGamma.R268CutAt

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| Take exactly the requested physical prefix; retain the literal rest.
public export
0 r268CutAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (tape : Transitions initial final) -> (at : Nat) ->
  LTE at (transitionCount tape) -> R268NativeCut tape at
r268CutAt {initial} tape Z _ = MkR268NativeCut initial NoTransitions tape Refl Refl
r268CutAt NoTransitions (S _) LTEZero impossible
r268CutAt (MoreTransitions edge rest) (S at) (LTESucc bound) =
  case r268CutAt rest at bound of
    MkR268NativeCut state front tail width exact =>
      MkR268NativeCut state (MoreTransitions edge front) tail (cong S width)
        (cong (MoreTransitions edge) exact)
