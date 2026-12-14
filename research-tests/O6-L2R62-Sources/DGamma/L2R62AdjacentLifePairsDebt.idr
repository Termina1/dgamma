module DGamma.L2R62AdjacentLifePairsDebt

import Data.List
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62AdjacentLifeDebt

%default total
%unbound_implicits off

||| Exact debt accounting for exchanging two complete Begin/Finish pairs
||| in a word. The four intermediate words are arithmetic only: no
||| scheduler is claimed to perform four separate lifecycle transitions.
export
0 adjacentLifePairsDebt : {name : Type} -> (bad : name -> name -> Bool) ->
  (past : List name) -> (a, b : name) -> (tail : List name) ->
  (0 inverted : bad a b = True) -> (0 ordered : bad b a = False) ->
  lifeOrderDebt bad (past ++ (a :: a :: b :: b :: tail)) =
    S (S (S (S (lifeOrderDebt bad (past ++ (b :: b :: a :: a :: tail))))))
adjacentLifePairsDebt bad past a b tail inverted ordered = trans
  (inside [a] (b :: tail)) (cong S (trans (inside [] (a :: b :: tail)) (cong S
    (trans (inside [b,a] tail) (cong S (inside [b] (a :: tail)))))))
  where
    0 inside : (earlier, later : List name) ->
      lifeOrderDebt bad (past ++ (earlier ++ (a :: b :: later))) =
        S (lifeOrderDebt bad (past ++ (earlier ++ (b :: a :: later))))
    inside earlier later = trans (cong (lifeOrderDebt bad) (appendAssociative past earlier (a :: b :: later)))
      (trans (adjacentLifeDebt bad (past ++ earlier) a b later inverted ordered)
        (cong S (cong (lifeOrderDebt bad) (sym (appendAssociative past earlier (b :: a :: later))))))
