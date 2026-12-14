module DGamma.R248FindAdjacentOrderSwap

import DGamma.CP5O19SurfaceSpike
import DGamma.R247SupportWordDecision
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Find an exact distinct single adjacency in the two actual order words.
||| No physical claim follows from this finite list search; the next stage
||| must inspect the selected source's native block geometry and guards.
public export
0 r248FindAdjacentOrderSwap :
  {name : Type} -> (nameEq : DecEq name) -> (source, target : List name) ->
  Maybe (AdjacentActorOrderSwap name source target)
r248FindAdjacentOrderSwap nameEq [] target = Nothing
r248FindAdjacentOrderSwap nameEq [_] target = Nothing
r248FindAdjacentOrderSwap {name} nameEq (first :: second :: rest) target =
  case decEq @{nameEq} first second of
    Yes same => descend target Refl
    No different => case r247SupportWordDecision nameEq target (second :: first :: rest) of
      Yes swapped => Just (MkAdjacentActorOrderSwap [] first second rest Refl swapped different)
      No notFirst => descend target Refl
  where
    0 descend : (observed : List name) -> target = observed ->
      Maybe (AdjacentActorOrderSwap name (first :: second :: rest) target)
    descend [] exact = Nothing
    descend (head :: tail) exact = case decEq @{nameEq} first head of
      No different => Nothing
      Yes same => case r248FindAdjacentOrderSwap nameEq (second :: rest) tail of
        Nothing => Nothing
        Just swap => Just (MkAdjacentActorOrderSwap (first :: actorPrefix swap)
          (actorLeft swap) (actorRight swap) (actorSuffix swap)
          (cong (first ::) (actorBeforeExact swap))
          (trans exact (trans (cong (\n => n :: tail) (sym same)) (cong (first ::) (actorAfterExact swap))))
          (actorDistinct swap))
