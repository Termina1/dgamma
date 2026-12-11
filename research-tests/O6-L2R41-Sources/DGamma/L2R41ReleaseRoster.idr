module DGamma.L2R41ReleaseRoster

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R30LeafFrames
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinguish an original member from the item appended at the end.
export
0 splitSnocMember : {name : Type} -> {0 n, added : name} -> (word : List name) ->
  (0 present : Elem n (word ++ [added])) -> Either (Elem n word) (n = added)
splitSnocMember [] Here = Right Refl
splitSnocMember [] (There later) = absurd later
splitSnocMember (_ :: tail) Here = Left Here
splitSnocMember (_ :: tail) (There later) = case splitSnocMember tail later of
  Left member => Left (There member)
  Right appended => Right appended
