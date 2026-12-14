module DGamma.L2R62AdjacentLifeDebt

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.List
import Data.Nat
import DGamma.L2R62LifeColumnDebt
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62LifeColumnSwap

%default total
%unbound_implicits off

||| One inverted adjacent pair contributes exactly one unit across
||| the complete word, in the presence of arbitrary prefix and suffix.
export
0 adjacentLifeDebt : {name : Type} -> (bad : name -> name -> Bool) ->
  (past : List name) -> (a, b : name) -> (tail : List name) ->
  (0 inverted : bad a b = True) -> (0 ordered : bad b a = False) ->
  lifeOrderDebt bad (past ++ (a :: b :: tail)) = S (lifeOrderDebt bad (past ++ (b :: a :: tail)))
adjacentLifeDebt bad past a b tail inverted ordered = descend past
  where
    0 oldCharge : lifeColumnDebt (bad a) (b :: tail) = S (lifeColumnDebt (bad a) tail)
    oldCharge = rewrite inverted in Refl

    0 newCharge : lifeColumnDebt (bad b) (a :: tail) = lifeColumnDebt (bad b) tail
    newCharge = rewrite ordered in Refl

    0 rotate : (x,y,z : Nat) -> x + (y + z) = y + (x + z)
    rotate x y z = trans (plusAssociative x y z) (trans
      (cong (\n => n + z) (plusCommutative x y)) (sym (plusAssociative y x z)))

    0 descend : (pre : List name) ->
      lifeOrderDebt bad (pre ++ (a :: b :: tail)) = S (lifeOrderDebt bad (pre ++ (b :: a :: tail)))
    descend [] = trans (cong (\n => n + lifeOrderDebt bad (b :: tail)) oldCharge)
      (trans (cong S (rotate (lifeColumnDebt (bad a) tail) (lifeColumnDebt (bad b) tail) (lifeOrderDebt bad tail)))
        (cong S (cong (\n => n + lifeOrderDebt bad (a :: tail)) (sym newCharge))))
    descend (h :: t) = trans
      (cong (\n => n + lifeOrderDebt bad (t ++ (a :: b :: tail))) (lifeColumnSwap (bad h) t a b tail))
      (trans (cong (lifeColumnDebt (bad h) (t ++ (b :: a :: tail)) +) (descend t))
        (sym (plusSuccRightSucc (lifeColumnDebt (bad h) (t ++ (b :: a :: tail))) (lifeOrderDebt bad (t ++ (b :: a :: tail))))))
