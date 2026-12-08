module DGamma.L2R32LocatedWord

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R23ChainWord
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

public export
wordSlot : {a : Type} -> Nat -> List a -> Maybe a
wordSlot _ [] = Nothing
wordSlot Z (x :: _) = Just x
wordSlot (S n) (_ :: xs) = wordSlot n xs
