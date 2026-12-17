module DGamma.CP5L3R17ReadLiveTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R17LiveTail
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect each original state, stopping at the first missing cell. No
||| comparison of callbacks, components, retirement, or lifecycle is made.
public export
0 l3r17ReadLiveTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, end : SystemState name key value world error} ->
  (tape : Transitions first end) -> Maybe (L3R17LiveTail nameEq selected tape)
l3r17ReadLiveTail nameEq selected NoTransitions = Just L3R17LiveEnd
l3r17ReadLiveTail nameEq selected (MoreTransitions {middle} edge rest) =
  checkHead (lookupFiber @{nameEq} selected (registry middle)) Refl
    (\() => l3r17ReadLiveTail nameEq selected rest)
  where
    0 checkHead : (observed : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber @{nameEq} selected (registry middle) = observed) ->
      (() -> Maybe (L3R17LiveTail nameEq selected rest)) ->
      Maybe (L3R17LiveTail nameEq selected (MoreTransitions edge rest))
    checkHead Nothing _ _ = Nothing
    checkHead (Just cell) found advance = case advance () of
      Nothing => Nothing
      Just later => Just (L3R17LiveStep edge rest cell found later)
