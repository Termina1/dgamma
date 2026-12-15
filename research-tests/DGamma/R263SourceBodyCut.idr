module DGamma.R263SourceBodyCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Data.List

%default total
%unbound_implicits off

||| The source body itself is split immediately after the consumed Finish.
||| The remainder ends at the original block end, not at the tape end.
public export
record R263SourceBodyCut
  {name, key, world, error : Type} {value : key -> Type}
  {first, final : SystemState name key value world error}
  (body : Transitions first final)
  (word : List (Action name key value world error, RuleTag)) where
  constructor MkR263SourceBodyCut
  finishState : SystemState name key value world error
  sourceConsumed : Transitions first finishState
  sourceResidue : Transitions finishState final
  0 sourceConsumedCount : transitionCount sourceConsumed = length word
  0 sourceBodyExact : appendTransitions sourceConsumed sourceResidue = body
