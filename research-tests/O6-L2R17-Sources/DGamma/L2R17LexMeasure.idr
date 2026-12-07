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

||| Each coordinate is computed from its actual catalog ordinal. No caller
||| chooses the count, root order, or distance; unanchored roots contribute 0.
public export
externalRootMeasure : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, finalState : SystemState name key value world error} ->
  {0 trace : Transitions first finalState} ->
  DecEq name -> DecEq key ->
  (trail : AvailabilityTrace name key world error value trace) ->
  Vect (length (scanRootCatalog 0 trail)) Nat
externalRootMeasure {name} {key} {world} {error} {value} nameEq keyEq trail =
  coordinates (scanRootCatalog 0 trail)
  where
    coordinates : (catalog : List (RootCatalogEntry name key world error value)) ->
      Vect (length catalog) Nat
    coordinates [] = []
    coordinates (root :: rest) =
      rootDistance nameEq keyEq trail (catalogOrdinal root) :: coordinates rest

||| Finite iteration of the numeric measure only. This does not certify
||| adjacency, full external-order evidence, phase transport, or endpoints.
public export
data LexVectorIteration : {count : Nat} -> Vect count Nat -> Vect count Nat -> Type where
  LexVectorDone : {count : Nat} -> (word : Vect count Nat) -> LexVectorIteration word word
  LexVectorMove : {count : Nat} -> {older, middle, finalWord : Vect count Nat} ->
    ExternalLexDecrease middle older -> LexVectorIteration middle finalWord ->
    LexVectorIteration older finalWord
