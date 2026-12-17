module DGamma.L2R112ScanChildWord

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R104WordAt
import DGamma.L2R109RawRequestName
import DGamma.L2R112ChildWordSearch

%default total
%unbound_implicits off

||| Search only names on stored insertions. The negative observation
||| covers every physical ordinal, even those outside the word.
export
scanChildWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nd : DecEq name) -> (child : name) -> (word : List (Action name key value world error)) -> ChildWordSearch child word
scanChildWord nd child [] = WordLacksChild (\_, _, _, read => case read of Refl impossible)
scanChildWord nd child (head :: tail) = examine head
  where
    0 onlyJust : {0 t : Type} -> {0 l, r : t} -> Just l = Just r -> l = r
    onlyJust Refl = Refl

    advance : (action : Action name key value world error) ->
      (0 miss : (parent : Parent name) -> (payload : Component key value world error) ->
        Just action = Just (OInsert child parent payload) -> Void) -> ChildWordSearch child (action :: tail)
    advance action miss = case scanChildWord nd child tail of
      WordHasChild slot parent payload read => WordHasChild (S slot) parent payload read
      WordLacksChild later => WordLacksChild (exclude miss later)
      where
        0 exclude : ((parent : Parent name) -> (payload : Component key value world error) ->
            Just action = Just (OInsert child parent payload) -> Void) ->
          ((slot : Nat) -> (parent : Parent name) -> (payload : Component key value world error) ->
            wordAt slot tail = Just (OInsert child parent payload) -> Void) ->
          (slot : Nat) -> (parent : Parent name) -> (payload : Component key value world error) ->
          wordAt slot (action :: tail) = Just (OInsert child parent payload) -> Void
        exclude noHead _ Z parent payload read = noHead parent payload read
        exclude _ noTail (S slot) parent payload read = noTail slot parent payload read

    examine : (action : Action name key value world error) -> ChildWordSearch child (action :: tail)
    examine (OInsert actor parent payload) = case decEq @{nd} actor child of
      Yes same => WordHasChild 0 parent payload (cong (\n => Just (OInsert n parent payload)) same)
      No distinct => advance (OInsert actor parent payload) (\_, _, read => distinct
        (onlyJust (cong (\op => rawRequestName (op, OInsertTag)) (onlyJust read))))
    examine (ORetire n) = advance (ORetire n) (\_, _, read => case read of Refl impossible)
    examine (ORemove n) = advance (ORemove n) (\_, _, read => case read of Refl impossible)
    examine (LBegin n) = advance (LBegin n) (\_, _, read => case read of Refl impossible)
    examine (LAdvance n) = advance (LAdvance n) (\_, _, read => case read of Refl impossible)
    examine (LDivert n) = advance (LDivert n) (\_, _, read => case read of Refl impossible)
    examine (LLeave n) = advance (LLeave n) (\_, _, read => case read of Refl impossible)
    examine (LUnload n) = advance (LUnload n) (\_, _, read => case read of Refl impossible)
