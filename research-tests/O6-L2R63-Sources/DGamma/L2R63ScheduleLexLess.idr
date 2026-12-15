module DGamma.L2R63ScheduleLexLess

import Data.Nat

%default total
%unbound_implicits off

||| Strict lexicographic descent. Secondary priority only acts on a
||| tied primary lifecycle debt; it never justifies a primary increase.
public export
data ScheduleLexLess : (new, old : (Nat, Nat)) -> Type where
  LessLifeDebt : {0 newLife, oldLife, newRoot, oldRoot : Nat} ->
    (0 smaller : LT newLife oldLife) -> ScheduleLexLess (newLife, newRoot) (oldLife, oldRoot)
  LessRootDebt : {0 newLife, oldLife, newRoot, oldRoot : Nat} ->
    (0 tied : newLife = oldLife) -> (0 smaller : LT newRoot oldRoot) ->
    ScheduleLexLess (newLife, newRoot) (oldLife, oldRoot)
