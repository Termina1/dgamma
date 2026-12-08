module DGamma.L2R29Rise

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R19IndexedCore
import DGamma.L2R28MoveInventory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| A bounded physical False/True adjacency in a binary word.
public export
data RiseAt : Nat -> List Bool -> Type where
  RiseHere : {tailBits : List Bool} -> RiseAt 0 (False :: True :: tailBits)
  RiseThere : {slot : Nat} -> {bit : Bool} -> {rest : List Bool} ->
              RiseAt slot rest -> RiseAt (S slot) (bit :: rest)
