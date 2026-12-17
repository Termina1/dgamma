module DGamma.L2R68ChainWordCount

import Data.List
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R23ChainWord
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Projection to the action word preserves the physical cursor width.
export
0 chainWordCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b : SystemState name key value world error} -> (run : Transitions a b) ->
  length (chainWord run) = transitionCount run
chainWordCount NoTransitions = Refl
chainWordCount (MoreTransitions (Fired ne ke action tag ran) rest) = cong S (chainWordCount rest)
