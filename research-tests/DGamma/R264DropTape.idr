module DGamma.R264DropTape

import DGamma.Calculus

%default total
%unbound_implicits off

||| Drop physical cells, keeping the real cut state and the typed suffix.
||| At exhaustion this saturates; proofs of an exact cut supply its width.
public export
0 r264DropTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} ->
  Nat -> Transitions first final -> (cut : SystemState name key value world error ** Transitions cut final)
r264DropTape {first} Z tape = (first ** tape)
r264DropTape {final} (S _) NoTransitions = (final ** NoTransitions)
r264DropTape (S n) (MoreTransitions _ rest) = r264DropTape n rest
