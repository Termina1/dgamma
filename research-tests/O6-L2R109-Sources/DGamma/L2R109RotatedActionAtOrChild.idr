module DGamma.L2R109RotatedActionAtOrChild

import Data.List
import DGamma.L2R104OriginSlot
import DGamma.L2R104WordAt

%default total
%unbound_implicits off

||| Rotation preserves full observations except at the single destination
||| of an item whose payload is not tied by the two public certificates.
export
0 rotatedActionAtOrChild : {a : Type} -> (front : List a) -> (c, cNew, b, f, t, d, r : a) -> (tail : List a) ->
  (slot : Nat) -> Either
    (wordAt (originSlot (length front) slot) (front ++ (c :: b :: f :: t :: d :: r :: tail)) =
      wordAt slot (front ++ (r :: cNew :: b :: f :: t :: d :: tail)))
    (slot = length front + 1)
rotatedActionAtOrChild [] c cNew b f t d r tail Z = Left Refl
rotatedActionAtOrChild [] c cNew b f t d r tail 1 = Right Refl
rotatedActionAtOrChild [] c cNew b f t d r tail 2 = Left Refl
rotatedActionAtOrChild [] c cNew b f t d r tail 3 = Left Refl
rotatedActionAtOrChild [] c cNew b f t d r tail 4 = Left Refl
rotatedActionAtOrChild [] c cNew b f t d r tail 5 = Left Refl
rotatedActionAtOrChild [] c cNew b f t d r tail (S (S (S (S (S (S q)))))) = Left Refl
rotatedActionAtOrChild (_ :: _) c cNew b f t d r tail Z = Left Refl
rotatedActionAtOrChild (_ :: front) c cNew b f t d r tail (S slot) =
  case rotatedActionAtOrChild front c cNew b f t d r tail slot of
    Left same => Left same
    Right childAt => Right (cong S childAt)
