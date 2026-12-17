module DGamma.L2R62LifeColumnDebt

import Data.List

%default total
%unbound_implicits off

||| Count every later occurrence contributing to one earlier occurrence.
public export
lifeColumnDebt : {name : Type} -> (name -> Bool) -> List name -> Nat
lifeColumnDebt bad [] = 0
lifeColumnDebt bad (a :: later) = if bad a then S (lifeColumnDebt bad later) else lifeColumnDebt bad later
