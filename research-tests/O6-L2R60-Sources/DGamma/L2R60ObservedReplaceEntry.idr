module DGamma.L2R60ObservedReplaceEntry

import Data.List
import Decidable.Equality
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Consume exactly the decision used by native ordered replacement. Both
||| selected and unselected branches preserve the position of the head.
export
0 replaceAtObservedHead : {key : Type} -> {value : key -> Type} ->
  (ne : DecEq key) -> (selected, current : key) -> (next : value selected) -> (old : value current) ->
  (tail : List (Binding key value)) -> (decision : Dec (selected = current)) ->
  (0 read : decEq @{ne} selected current = decision) ->
  replaceEntries @{ne} selected next (Bind current old :: tail) =
    case decision of
      Yes Refl => Bind selected next :: tail
      No _ => Bind current old :: replaceEntries @{ne} selected next tail
replaceAtObservedHead ne selected current next old tail (Yes same) read = case same of
  Refl => rewrite read in Refl
replaceAtObservedHead ne selected current next old tail (No _) read = rewrite read in Refl
