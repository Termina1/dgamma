module DGamma.R247MarkOutside

import DGamma.Calculus
import DGamma.CP3
import DGamma.R247LifecycleMark
import DGamma.R247LifecycleWord
import DGamma.R247LifecycleMarkView
import DGamma.R247ObserveLifecycleMark
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r247MarkOutside :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> NoLifecycleBy selected trace ->
  All (\mark => Not (mark = Just True)) (r247LifecycleWord nameEq selected trace)
r247MarkOutside nameEq selected NoLifecycleByEnd = []
r247MarkOutside nameEq selected (NoLifecycleByStep edge rest notOwned tail) =
  rejected (r247ObserveLifecycleMark nameEq selected edge) :: r247MarkOutside nameEq selected tail
  where
    0 rejected : {mark : Maybe Bool} -> R247LifecycleMarkView selected edge mark -> Not (mark = Just True)
    rejected (R247NonLifecycle _) equal = case equal of Refl impossible
    rejected (R247SelectedLifecycle life owner) _ = notOwned life owner
    rejected (R247ForeignLifecycle _ _) equal = case equal of Refl impossible
