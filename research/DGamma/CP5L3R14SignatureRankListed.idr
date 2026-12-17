module DGamma.CP5L3R14SignatureRankListed

import DGamma.CP5L3R14SignatureRank
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful lookup is membership of the exact signature/rank pair.
public export
0 l3r14SignatureRankListed :
  (rows : List (List (Maybe Nat), Nat)) -> (signature : List (Maybe Nat)) ->
  (rank : Nat) -> l3r14SignatureRank rows signature = Just rank ->
  Elem (signature, rank) rows
l3r14SignatureRankListed [] signature rank Refl impossible
l3r14SignatureRankListed ((listed, current) :: rest) signature rank exact =
  readDecision (decEq @{the (DecEq (List (Maybe Nat))) %search} listed signature) Refl
  where
    0 readDecision : (decision : Dec (listed = signature)) ->
      decEq @{the (DecEq (List (Maybe Nat))) %search} listed signature = decision ->
      Elem (signature, rank) ((listed, current) :: rest)
    readDecision (Yes same) seen =
      case same of
        Refl => case trans {a = Just current} (sym (rewrite seen in Refl)) exact of
          Refl => Here
    readDecision (No different) seen =
      There (l3r14SignatureRankListed rest signature rank
        (trans (sym (rewrite seen in Refl)) exact))
