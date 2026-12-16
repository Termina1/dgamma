module DGamma.L2R82PrefixRankLex

import Data.Nat
import Data.Vect
import DGamma.L2R77RootLexAtRank

%default total
%unbound_implicits off

||| Build RankPast structurally from a literal shared distance prefix.
||| No equality decision, name search or rank guard is executed.
export
0 prefixRankLex : {name : Type} -> {n, m : Nat} -> {selected : name} ->
  {suffixOrder : Vect m name} -> {newer, older : Vect m Nat} ->
  (prior : Vect n name) -> (distances : Vect n Nat) ->
  RootLexAtRank 0 suffixOrder selected newer older ->
  RootLexAtRank n (prior ++ suffixOrder) selected (distances ++ newer) (distances ++ older)
prefixRankLex [] [] suffix = suffix
prefixRankLex (_ :: names) (_ :: distances) suffix = RankPast (prefixRankLex names distances suffix)
