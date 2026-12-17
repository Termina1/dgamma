module DGamma.L2R77ForgetRankLex

import Data.Vect
import DGamma.L2R18PhaseLexMove
import DGamma.L2R77RootLexAtRank

%default total
%unbound_implicits off

||| Forget the rank only after the stronger witness has been built.
export
0 forgetRankLex : {name : Type} -> {n, rank : Nat} ->
  {order : Vect n name} -> {root : name} -> {newer, older : Vect n Nat} ->
  RootLexAtRank rank order root newer older -> RootLexProgress order root newer older
forgetRankLex (RankHere strict) = RootLexAt strict
forgetRankLex (RankPast later) = RootLexPast (forgetRankLex later)
