module DGamma.L2R77CheckRankLex

import Data.Nat
import Data.Vect
import Decidable.Equality
import DGamma.L2R77RankLexRefusal
import DGamma.L2R77RootLexAtRank

%default total
%unbound_implicits off

||| Descend by position, never by name. Compare names only at the given
||| rank; earlier rows must have equal distances even if names repeat.
export
checkRankLex : (ne : DecEq Nat) -> {n : Nat} -> (rank, root : Nat) ->
  (order : Vect n Nat) -> (newer, older : Vect n Nat) ->
  Either RankLexRefusal (RootLexAtRank rank order root newer older)
checkRankLex ne rank root [] [] [] = Left RankOutsideCatalog
checkRankLex ne Z root (here :: later) (new :: newer) (old :: older) =
  case decEq @{ne} here root of
    No _ => Left (WrongNameAtRank root here)
    Yes eq => case isLT new old of
      No _ => Left (SelectedDistanceNotStrict old new)
      Yes strict => Right (replace {p = \selected => RootLexAtRank Z (here :: later) selected (new :: newer) (old :: older)} eq (RankHere strict))
checkRankLex ne (S rank) root (here :: later) (new :: newer) (old :: older) =
  case decEq @{the (DecEq Nat) %search} old new of
    No _ => Left (EarlierDistanceChanged old new)
    Yes eq => case checkRankLex ne rank root later newer older of
      Left rejected => Left (AfterEqualDistance rejected)
      Right progress => Right (replace {p = \head => RootLexAtRank (S rank) (here :: later) root (head :: newer) (old :: older)} eq (RankPast progress))
