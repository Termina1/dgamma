module DGamma.L2R76ReadSelectedLex

import Data.Nat
import Data.Vect
import Decidable.Equality
import DGamma.L2R18PhaseLexMove

%default total
%unbound_implicits off

||| Check the first occurrence of the requested root in this exact order.
||| Every earlier coordinate must be equal, and the selected one strictly
||| smaller. No result is inferred for an absent root or a failed check.
export
readSelectedLex : (ne : DecEq Nat) -> {n : Nat} -> (selected : Nat) ->
  (order : Vect n Nat) -> (newer, older : Vect n Nat) ->
  Maybe (RootLexProgress order selected newer older)
readSelectedLex ne selected [] [] [] = Nothing
readSelectedLex ne selected (here :: later) (new :: newer) (old :: older) =
  case decEq @{ne} here selected of
    Yes same => case isLT new old of
      Yes strict => Just (replace {p = \wanted => RootLexProgress (here :: later) wanted (new :: newer) (old :: older)} same (RootLexAt strict))
      No _ => Nothing
    No _ => case decEq @{the (DecEq Nat) %search} old new of
      No _ => Nothing
      Yes same => case readSelectedLex ne selected later newer older of
        Nothing => Nothing
        Just progress => Just (replace {p = \head => RootLexProgress (here :: later) selected (head :: newer) (old :: older)} same (RootLexPast progress))
