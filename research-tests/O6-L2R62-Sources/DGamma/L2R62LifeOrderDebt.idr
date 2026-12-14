module DGamma.L2R62LifeOrderDebt

import Data.List
import DGamma.L2R62LifeColumnDebt

%default total
%unbound_implicits off

||| Count all inverted pairs of lifecycle actions, not the position of
||| one selected actor. The caller chooses its scheduling order policy.
public export
lifeOrderDebt : {name : Type} -> (name -> name -> Bool) -> List name -> Nat
lifeOrderDebt bad [] = 0
lifeOrderDebt bad (a :: later) = lifeColumnDebt (bad a) later + lifeOrderDebt bad later
