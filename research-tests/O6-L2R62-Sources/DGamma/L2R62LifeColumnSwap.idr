module DGamma.L2R62LifeColumnSwap

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.List
import DGamma.L2R62LifeColumnDebt

%default total
%unbound_implicits off

||| Every earlier occurrence contributes equally to the two permutations
||| of the later pair. This accounts for all unchanged prefix terms.
export
0 lifeColumnSwap : {name : Type} -> (bad : name -> Bool) -> (past : List name) ->
  (a, b : name) -> (tail : List name) ->
  lifeColumnDebt bad (past ++ (a :: b :: tail)) = lifeColumnDebt bad (past ++ (b :: a :: tail))
lifeColumnSwap bad past a b tail = go past
  where
    bump : Bool -> Nat -> Nat
    bump False n = n
    bump True n = S n

    0 expose : (x : name) -> (xs : List name) -> (flag : Bool) -> (0 readFlag : bad x = flag) ->
      lifeColumnDebt bad (x :: xs) = bump flag (lifeColumnDebt bad xs)
    expose x xs False readFlag = rewrite readFlag in Refl
    expose x xs True readFlag = rewrite readFlag in Refl

    0 commuteCharges : (x, y : Bool) -> (n : Nat) -> bump x (bump y n) = bump y (bump x n)
    commuteCharges False False n = Refl
    commuteCharges False True n = Refl
    commuteCharges True False n = Refl
    commuteCharges True True n = Refl

    0 countTwo : (one, two : name) ->
      lifeColumnDebt bad (one :: two :: tail) = bump (bad one) (bump (bad two) (lifeColumnDebt bad tail))
    countTwo one two = trans (expose one (two :: tail) (bad one) Refl)
      (cong (bump (bad one)) (expose two tail (bad two) Refl))

    0 go : (pre : List name) ->
      lifeColumnDebt bad (pre ++ (a :: b :: tail)) = lifeColumnDebt bad (pre ++ (b :: a :: tail))
    go [] = trans (countTwo a b) (trans (commuteCharges (bad a) (bad b) (lifeColumnDebt bad tail)) (sym (countTwo b a)))
    go (h :: t) = trans (expose h (t ++ (a :: b :: tail)) (bad h) Refl)
      (trans (cong (bump (bad h)) (go t)) (sym (expose h (t ++ (b :: a :: tail)) (bad h) Refl)))
