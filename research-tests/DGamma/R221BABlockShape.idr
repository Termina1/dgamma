module DGamma.R221BABlockShape

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Data.Nat
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Make a native cut. The middle state and both segments come from the trace
||| constructor, not from an externally supplied state or a state cast.
public export
0 r221SplitNative :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Nat -> (trace : Transitions first last) ->
  (middle : SystemState name key value world error **
    front : Transitions first middle ** back : Transitions middle last **
    appendTransitions front back = trace)
r221SplitNative {first} Z trace = (first ** NoTransitions ** trace ** Refl)
r221SplitNative {first} (S count) NoTransitions =
  (first ** NoTransitions ** NoTransitions ** Refl)
r221SplitNative (S count) (MoreTransitions step rest) =
  case r221SplitNative count rest of
    (middle ** front ** back ** exact) =>
      (middle ** MoreTransitions step front ** back ** cong (MoreTransitions step) exact)
