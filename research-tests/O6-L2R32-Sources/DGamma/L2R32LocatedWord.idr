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

||| A finite word observation is tied to the exact located ordinal on the
||| native trace. This does not identify any states by comparing words.
export
0 locatedWordSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  {action : Action name key value world error} -> (occ : LocatedActionOccurrence action run) ->
  wordSlot (locatedActionOrdinal occ) (chainWord run) = Just action
locatedWordSlot {name} {key} {world} {error} {value} occ =
  trans (cong (\run => wordSlot (locatedActionOrdinal occ) (chainWord run)) (sym (actionOccurrenceDecomposition occ)))
    (trans (after (beforeActionOccurrence occ) (locatedTransition occ) (afterActionOccurrence occ)) (cong Just (locatedAction occ)))
  where
    0 after : {start, before, middle, end : SystemState name key value world error} ->
      (past : Transitions start before) -> (edge : Transition before middle) -> (tail : Transitions middle end) ->
      wordSlot (transitionCount past) (chainWord (appendTransitions past (MoreTransitions edge tail))) = Just (transitionAction edge)
    after NoTransitions (Fired ne ke a tag checked) tail = Refl
    after (MoreTransitions (Fired ne ke a tag checked) rest) edge tail = after rest edge tail
