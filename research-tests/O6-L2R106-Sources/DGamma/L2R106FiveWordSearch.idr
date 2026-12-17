module DGamma.L2R106FiveWordSearch

import Data.List
import Data.Maybe
import DGamma.Calculus
import DGamma.L2R104WordAt

%default total
%unbound_implicits off

||| Found means a read of the exact slot and original payload. Missing
||| is full absence at every ordinal, not merely failure of a root-cut test.
public export
data FiveWordSearch : List (Action Nat Bool (\_ => Unit) Unit String) -> Type where
  WordHasFive : {0 word : List (Action Nat Bool (\_ => Unit) Unit String)} ->
    (slot : Nat) -> (0 parent : Parent Nat) -> (0 payload : Component Bool (\_ => Unit) Unit String) ->
    (0 read : wordAt slot word = Just (OInsert 5 parent payload)) -> FiveWordSearch word
  WordLacksFive : {0 word : List (Action Nat Bool (\_ => Unit) Unit String)} ->
    (0 absent : (slot : Nat) -> (parent : Parent Nat) -> (payload : Component Bool (\_ => Unit) Unit String) ->
      wordAt slot word = Just (OInsert 5 parent payload) -> Void) -> FiveWordSearch word
