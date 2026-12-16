module DGamma.CP5CanonicalStableChoice

import DGamma.Coeffects
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import Data.List.Elem
import Data.Maybe

%default total
%unbound_implicits off

private
0 antisymmetricWord : {rank : Nat -> Nat} -> {xs, ys : List Nat} ->
  LexPriority rank xs ys -> LexPriority rank ys xs -> xs = ys
antisymmetricWord EndPriority EndPriority = Refl
antisymmetricWord (SamePriorityHead {head} a) (SamePriorityHead b) = cong (head ::) (antisymmetricWord a b)
antisymmetricWord (SamePriorityHead _) (BetterPriorityHead distinct _) = void (distinct Refl)
antisymmetricWord (BetterPriorityHead distinct _) (SamePriorityHead _) = void (distinct Refl)
antisymmetricWord (BetterPriorityHead distinct a) (BetterPriorityHead _ b) = void (distinct (preferUnique a b))

||| Stable addresses are the actual vertices. Native proof types and
||| catalog tables need not be definitionally equal across presentations:
||| minimization only observes whether rechecking a complete word succeeds.
export
0 checkedChoiceFromSameStableInputs : {rank : Nat -> Nat} -> {validL, validR : List Nat -> Type} ->
  {checkL : (ids : List Nat) -> Maybe (validL ids)} -> {checkR : (ids : List Nat) -> Maybe (validR ids)} ->
  (rosterL, rosterR : List Nat) -> UniqueKeys rosterL -> UniqueKeys rosterR -> SameVertices rosterL rosterR ->
  ((ids : List Nat) -> Reorders rosterL ids -> Reorders rosterR ids -> isJust (checkL ids) = isJust (checkR ids)) ->
  (left : LeastCheckedWord rank validL checkL (allOccurrenceOrders rosterL)) ->
  (right : LeastCheckedWord rank validR checkR (allOccurrenceOrders rosterR)) -> selectedWord left = selectedWord right
checkedChoiceFromSameStableInputs rosterL rosterR uniqueL uniqueR same agree left right =
  compare (occurrenceEnumerationSound rosterL (enumerated left)) (occurrenceEnumerationSound rosterR (enumerated right))
  where
    0 compare : Reorders rosterL (selectedWord left) -> Reorders rosterR (selectedWord right) -> selectedWord left = selectedWord right
    compare leftIn rightIn = finish
      (reorderFromDistinctVertices rosterR (selectedWord left) uniqueR (reordersUnique leftIn uniqueL)
        (\node => (\member => fst (reordersSameVertices leftIn node) (snd (same node) member),
                   \member => fst (same node) (snd (reordersSameVertices leftIn node) member)) ))
      (reorderFromDistinctVertices rosterL (selectedWord right) uniqueL (reordersUnique rightIn uniqueR)
        (\node => (\member => fst (reordersSameVertices rightIn node) (fst (same node) member),
                   \member => snd (same node) (snd (reordersSameVertices rightIn node) member)) ))
      where
        0 finish : Reorders rosterR (selectedWord left) -> Reorders rosterL (selectedWord right) -> selectedWord left = selectedWord right
        finish leftOverRight rightOverLeft = antisymmetricWord
          (preferredAmongChecked left (selectedWord right) (occurrenceEnumerationCovers rightOverLeft)
            (trans (agree (selectedWord right) rightOverLeft rightIn) (actuallyChecked right)))
          (preferredAmongChecked right (selectedWord left) (occurrenceEnumerationCovers leftOverRight)
            (trans (sym (agree (selectedWord left) leftIn leftOverRight)) (actuallyChecked left)))
