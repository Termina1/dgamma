module DGamma.R251NativeRosterUnique

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R251ReadYes
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Membership identifies one position on each independently ordered roster.
public export
0 r251NativeRosterUnique : (side : Bool) -> UniqueKeys {key = Nat} (if side then [0,3,2,1] else [0,3,1,2])
r251NativeRosterUnique side = certify side
  where
    0 check : (word : List Nat) -> Dec (UniqueKeys word)
    check [] = Yes UniqueNil
    check (head :: rest) = case isElem @{r45NameEq} head rest of
      Yes member => No (\(UniqueCons absent _) => absent member)
      No absent => case check rest of
        No reject => No (\(UniqueCons _ unique) => reject unique)
        Yes unique => Yes (UniqueCons absent unique)

    0 certify : (swapped : Bool) -> UniqueKeys {key = Nat} (if swapped then [0,3,2,1] else [0,3,1,2])
    certify False = r251ReadYes (check [0,3,1,2]) Refl
    certify True = r251ReadYes (check [0,3,2,1]) Refl
