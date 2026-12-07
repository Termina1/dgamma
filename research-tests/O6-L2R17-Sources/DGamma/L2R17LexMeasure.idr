module DGamma.L2R17LexMeasure

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import Data.List
import Data.Nat
import Data.Vect
import Decidable.Equality
import Control.WellFounded

%default total
%unbound_implicits off

||| Fixed-length distance vectors, in the same external input order. Prior
||| coordinates are unchanged, the selected one decreases, and later
||| coordinates may increase. This relation alone is not a legal move.
public export
data ExternalLexDecrease : {count : Nat} -> Vect count Nat -> Vect count Nat -> Type where
  ExternalEarlierLess : {count, newer, older : Nat} -> {newerTail, olderTail : Vect count Nat} ->
    LT newer older -> ExternalLexDecrease (newer :: newerTail) (older :: olderTail)
  ExternalEarlierEqual : {count, coordinate : Nat} -> {newerTail, olderTail : Vect count Nat} ->
    ExternalLexDecrease newerTail olderTail ->
    ExternalLexDecrease (coordinate :: newerTail) (coordinate :: olderTail)
