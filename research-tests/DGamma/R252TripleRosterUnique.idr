module DGamma.R252TripleRosterUnique

import DGamma.Coeffects
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R251ReadYes
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Different roster members denote distinct native lifecycle owners.
public export
0 r252TripleRosterUnique : UniqueKeys {key = Nat} [0,3,1,2,4]
r252TripleRosterUnique = r251ReadYes (check [0,3,1,2,4]) Refl
  where
    0 check : (word : List Nat) -> Dec (UniqueKeys word)
    check [] = Yes UniqueNil
    check (head :: rest) = case isElem @{r45NameEq} head rest of
      Yes member => No (\(UniqueCons absent _) => absent member)
      No absent => case check rest of
        No reject => No (\(UniqueCons _ unique) => reject unique)
        Yes unique => Yes (UniqueCons absent unique)
