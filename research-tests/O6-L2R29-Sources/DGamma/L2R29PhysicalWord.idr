module DGamma.L2R29PhysicalWord

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Pure word surgery at a caller-supplied physical cut. On an out-of-range
||| cut this is the identity; admittedRise independently excludes that case.
public export
swapAdjacentAt : {a : Type} -> Nat -> List a -> List a
swapAdjacentAt Z (one :: two :: rest) = two :: one :: rest
swapAdjacentAt Z word = word
swapAdjacentAt (S cut) (label :: rest) = label :: swapAdjacentAt cut rest
swapAdjacentAt (S cut) [] = []
