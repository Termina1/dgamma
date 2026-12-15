module DGamma.R269EdgeWordWidth

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268EdgeWord

%default total
%unbound_implicits off

public export
0 r269EdgeWordWidth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (tape : Transitions first last) ->
  length (r268EdgeWord tape) = transitionCount tape
r269EdgeWordWidth NoTransitions = Refl
r269EdgeWordWidth (MoreTransitions _ tail) = cong S (r269EdgeWordWidth tail)
