module DGamma.L2R104RotatedWordAt

import Data.List
import DGamma.L2R104OriginSlot
import DGamma.L2R104WordAt

%default total
%unbound_implicits off

||| Position-wise agreement for one right-to-left rotation of six requests.
||| The common leading and trailing words are not restricted.
export
0 rotatedWordAt : {a : Type} -> (front : List a) -> (c, b, f, t, d, r : a) -> (tail : List a) ->
  (slot : Nat) -> wordAt (originSlot (length front) slot) (front ++ (c :: b :: f :: t :: d :: r :: tail)) =
    wordAt slot (front ++ (r :: c :: b :: f :: t :: d :: tail))
rotatedWordAt [] c b f t d r tail Z = Refl
rotatedWordAt [] c b f t d r tail 1 = Refl
rotatedWordAt [] c b f t d r tail 2 = Refl
rotatedWordAt [] c b f t d r tail 3 = Refl
rotatedWordAt [] c b f t d r tail 4 = Refl
rotatedWordAt [] c b f t d r tail 5 = Refl
rotatedWordAt [] c b f t d r tail (S (S (S (S (S (S q)))))) = Refl
rotatedWordAt (x :: front) c b f t d r tail Z = Refl
rotatedWordAt (x :: front) c b f t d r tail (S slot) = rotatedWordAt front c b f t d r tail slot
