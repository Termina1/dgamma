module DGamma.CP5L3R14SignatureRank

import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| First matching signature wins; unrelated programs are unranked.
public export
l3r14SignatureRank : List (List (Maybe Nat), Nat) -> List (Maybe Nat) -> Maybe Nat
l3r14SignatureRank [] signature = Nothing
l3r14SignatureRank ((listed, rank) :: rest) signature =
  case decEq @{the (DecEq (List (Maybe Nat))) %search} listed signature of
    Yes _ => Just rank
    No _ => l3r14SignatureRank rest signature
