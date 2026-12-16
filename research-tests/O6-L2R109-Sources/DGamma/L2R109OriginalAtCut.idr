module DGamma.L2R109OriginalAtCut

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut

%default total
%unbound_implicits off

||| Decompose the original tape at the actual early cut and original
||| late Root. The post-birth tail here is the occurrence's own tail.
export
0 originalAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} ->
  {0 whole : Transitions first final} -> {root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) whole) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  appendTransitions (cutPrefix cut)
    (appendTransitions (cutSuffix cut) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))) = whole
originalAtCut birth cut = trans
  (sym (appendTransitionsAssociative (cutPrefix cut) (cutSuffix cut)
    (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))))
  (trans (cong (\front => appendTransitions front (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)))
    (cutSplit cut)) (actionOccurrenceDecomposition birth))
