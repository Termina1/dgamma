module DGamma.R240SealedHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R236NativeTape
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The first physical edge of a known nonempty returned suffix, keeping
||| the exact rest and dependent split. The action alone does not give a tag.
public export
record R240SuffixHead
  {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (suffix : Transitions first last) (action : Action name key value world error) where
  constructor MkR240SuffixHead
  suffixNext : SystemState name key value world error
  suffixHead : Transition first suffixNext
  suffixRest : Transitions suffixNext last
  0 suffixSplit : MoreTransitions suffixHead suffixRest = suffix
  0 suffixAction : transitionAction suffixHead = action
