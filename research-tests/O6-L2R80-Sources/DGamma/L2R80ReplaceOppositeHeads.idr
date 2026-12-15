module DGamma.L2R80ReplaceOppositeHeads

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.L2R14LocalOperations

%default total
%unbound_implicits off

||| Replacing a foreign owner traverses both physical heads in their own
||| order; both tails undergo the same replacement.
export
0 replaceOppositeHeads : {row : Type} -> (ne : DecEq Nat) -> (actor, left, right : Nat) ->
  (0 foreignLeft : Not (actor = left)) -> (0 foreignRight : Not (actor = right)) ->
  (owner, a, b : row) -> (base : List (Binding Nat (\_ => row))) ->
  (replaceEntries @{ne} actor owner (Bind left a :: Bind right b :: base) =
    Bind left a :: Bind right b :: replaceEntries @{ne} actor owner base,
   replaceEntries @{ne} actor owner (Bind right b :: Bind left a :: base) =
    Bind right b :: Bind left a :: replaceEntries @{ne} actor owner base)
replaceOppositeHeads ne actor left right foreignLeft foreignRight owner a b base =
  (trans (localReplaceFreshHead ne actor left owner a (Bind right b :: base) foreignLeft (decEq @{ne} actor left) Refl)
    (cong (Bind left a ::) (localReplaceFreshHead ne actor right owner b base foreignRight (decEq @{ne} actor right) Refl)),
   trans (localReplaceFreshHead ne actor right owner b (Bind left a :: base) foreignRight (decEq @{ne} actor right) Refl)
    (cong (Bind right b ::) (localReplaceFreshHead ne actor left owner a base foreignLeft (decEq @{ne} actor left) Refl)))
