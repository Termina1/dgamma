module DGamma.L2R77NativePrefixAt

import Data.DPair
import Data.Maybe
import DGamma.Calculus

%default total
%unbound_implicits off

||| Follow a count on the actual native tape and retain precisely the
||| prefix edges and their endpoint. No word or evaluator is consulted.
public export
0 nativePrefixAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Nat -> Transitions first last -> Maybe (mid : SystemState name key value world error ** Transitions first mid)
nativePrefixAt {first} Z run = Just (first ** NoTransitions)
nativePrefixAt (S count) NoTransitions = Nothing
nativePrefixAt (S count) (MoreTransitions edge tail) = case nativePrefixAt count tail of
  Nothing => Nothing
  Just (mid ** pre) => Just (mid ** MoreTransitions edge pre)
