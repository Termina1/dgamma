module DGamma.L2R106ScanFiveWord

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R104WordAt
import DGamma.L2R106RawFiveAction
import DGamma.L2R106DecideFiveAction
import DGamma.L2R106FiveWordSearch

%default total
%unbound_implicits off

||| One left-to-right pass over the historical raw request word.
export
scanFiveWord : (word : List (Action Nat Bool (\_ => Unit) Unit String)) -> FiveWordSearch word
scanFiveWord [] = WordLacksFive (\_, _, _, read => case read of Refl impossible)
scanFiveWord (head :: tail) = case decideFiveAction head of
  Yes (InsertsFive {parent} {component}) => WordHasFive 0 parent component Refl
  No notHead => case scanFiveWord tail of
    WordHasFive slot parent payload read => WordHasFive (S slot) parent payload read
    WordLacksFive notTail => WordLacksFive (absent notHead notTail)
  where
    0 absent : (RawFiveAction head -> Void) ->
      ((slot : Nat) -> (parent : Parent Nat) -> (payload : Component Bool (\_ => Unit) Unit String) ->
        wordAt slot tail = Just (OInsert 5 parent payload) -> Void) ->
      (slot : Nat) -> (parent : Parent Nat) -> (payload : Component Bool (\_ => Unit) Unit String) ->
      wordAt slot (head :: tail) = Just (OInsert 5 parent payload) -> Void
    absent notHead _ Z parent payload read =
      notHead (replace {p = RawFiveAction} (sym (onlyJust read)) (InsertsFive {parent} {component = payload}))
      where
        0 onlyJust : {a : Type} -> {x, y : a} -> Just x = Just y -> x = y
        onlyJust Refl = Refl
    absent _ notTail (S slot) parent payload read = notTail slot parent payload read
