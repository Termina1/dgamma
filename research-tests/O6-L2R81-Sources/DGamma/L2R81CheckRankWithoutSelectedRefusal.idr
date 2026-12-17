module DGamma.L2R81CheckRankWithoutSelectedRefusal

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77RootLexAtRank
import DGamma.L2R81VectListCons
import DGamma.L2R81SelectedRankRefusal

%default total
%unbound_implicits off

||| All native rank guards remain. A selected negative comparison alone
||| is contradictory under the supplied, erased projection proof. Even
||| a refusal under AfterEqualDistance cannot have that cause.
export
checkRankWithoutSelectedRefusal : (ne : DecEq Nat) -> {n : Nat} -> (rank, root : Nat) ->
  (order : Vect n Nat) -> (newer, older : Vect n Nat) ->
  (0 strictAt : (new, old : Nat) ->
    (0 newSeen : head' (drop rank (toList newer)) = Just new) ->
    (0 oldSeen : head' (drop rank (toList older)) = Just old) -> LT new old) ->
  Either (Subset RankLexRefusal (\refusal => selectedRankRefusal refusal = False)) (RootLexAtRank rank order root newer older)
checkRankWithoutSelectedRefusal ne rank root [] [] [] strictAt = Left (Element RankOutsideCatalog Refl)
checkRankWithoutSelectedRefusal ne Z root (here :: later) (new :: newer) (old :: older) strictAt =
  case decEq @{ne} here root of
    No _ => Left (Element (WrongNameAtRank root here) Refl)
    Yes eq => case isLT new old of
      No bad => void (bad (strictAt new old (cong head' (vectListCons new newer)) (cong head' (vectListCons old older))))
      Yes strict => Right (replace {p = \selected => RootLexAtRank Z (here :: later) selected (new :: newer) (old :: older)} eq (RankHere strict))
checkRankWithoutSelectedRefusal ne (S rank) root (here :: later) (new :: newer) (old :: older) strictAt =
  case decEq @{the (DecEq Nat) %search} old new of
    No _ => Left (Element (EarlierDistanceChanged old new) Refl)
    Yes eq => case checkRankWithoutSelectedRefusal ne rank root later newer older
      (\a, b, atNew, atOld => strictAt a b
        (trans (cong (head' . drop (S rank)) (vectListCons new newer)) atNew)
        (trans (cong (head' . drop (S rank)) (vectListCons old older)) atOld)) of
      Left (Element rejected clean) => Left (Element (AfterEqualDistance rejected) clean)
      Right progress => Right (replace {p = \head => RootLexAtRank (S rank) (here :: later) root (head :: newer) (old :: older)} eq (RankPast progress))
