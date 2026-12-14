module DGamma.R247LifecycleWordAppend

import DGamma.Calculus
import DGamma.CP3
import DGamma.R247LifecycleMark
import DGamma.R247LifecycleWord
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r247LifecycleWordAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, cut, end : SystemState name key value world error} ->
  (earlier : Transitions first cut) -> (later : Transitions cut end) ->
  r247LifecycleWord nameEq selected (appendTransitions earlier later) =
    r247LifecycleWord nameEq selected earlier ++ r247LifecycleWord nameEq selected later
r247LifecycleWordAppend nameEq selected NoTransitions later = Refl
r247LifecycleWordAppend nameEq selected (MoreTransitions step rest) later =
  cong (r247LifecycleMark nameEq selected step ::) (r247LifecycleWordAppend nameEq selected rest later)
