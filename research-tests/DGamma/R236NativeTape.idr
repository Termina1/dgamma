module DGamma.R236NativeTape

import DGamma.Calculus
import DGamma.CP3
import Data.Nat

%default total
%unbound_implicits off

||| Read at most the requested number of actual native edges, retaining
||| the exact endpoint and edge objects. The count is only a cut selector.
export
0 r236TakeNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> Nat -> Transitions a z ->
  (b : SystemState name key value world error ** Transitions a b)
r236TakeNative {a} Z native = (a ** NoTransitions)
r236TakeNative (S _) NoTransitions = (_ ** NoTransitions)
r236TakeNative {name} {key} {world} {error} {value} {a} (S more)
  (MoreTransitions {middle} step rest) = prepend (r236TakeNative more rest)
  where
    0 prepend : (b : SystemState name key value world error ** Transitions middle b) ->
      (b : SystemState name key value world error ** Transitions a b)
    prepend (b ** tape) = (b ** MoreTransitions step tape)

||| Drop actual edges rather than reconstruct a suffix from labels.
export
0 r236DropNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> Nat -> Transitions a z ->
  (b : SystemState name key value world error ** Transitions b z)
r236DropNative {a} Z native = (a ** native)
r236DropNative (S _) NoTransitions = (_ ** NoTransitions)
r236DropNative (S more) (MoreTransitions _ rest) = r236DropNative more rest
