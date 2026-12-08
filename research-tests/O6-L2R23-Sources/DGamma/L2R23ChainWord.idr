module DGamma.L2R23ChainWord

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import Data.List

%default total
%unbound_implicits off

||| Executable labels of the actual checked chain, independently of any
||| particular availability reification of that chain.
public export
chainWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  Transitions first last -> List (Action name key value world error)
chainWord NoTransitions = []
chainWord (MoreTransitions (Fired ne ke action tag checked) later) = action :: chainWord later
