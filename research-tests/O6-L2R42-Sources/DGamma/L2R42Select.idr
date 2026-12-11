module DGamma.L2R42Select

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.L2R41ReleaseScript
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Rotate the entire front behind the back, using only physical
||| head-to-tail moves. The front length decreases on every recursion.
export
rotateReleasePrefix : {name : Type} -> (front, back : List name) ->
  ReleaseOrder (front ++ back) (back ++ front)
rotateReleasePrefix [] back = rewrite appendNilRightNeutral back in OrderIdentity back
rotateReleasePrefix (head :: tail) back = OrderThen (OrderRotate head (tail ++ back))
  (rewrite sym (appendAssociative tail back [head]) in
   rewrite appendAssociative back [head] tail in
   rotateReleasePrefix tail (back ++ [head]))

||| Swap adjacent heads by moving the old head behind the whole word,
||| then rotating the remaining tail behind that old head.
export
swapReleaseHeads : {name : Type} -> (a, b : name) -> (tail : List name) ->
  ReleaseOrder (a :: b :: tail) (b :: a :: tail)
swapReleaseHeads a b tail = OrderThen (OrderRotate a (b :: tail))
  (OrderBelow b (rotateReleasePrefix tail [a]))
