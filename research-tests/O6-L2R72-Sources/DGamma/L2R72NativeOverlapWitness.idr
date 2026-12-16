module DGamma.L2R72NativeOverlapWitness

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R7ObservedAny
import DGamma.L2R7ReleaseDecode

%default total
%unbound_implicits off

||| Extract both declaration memberships from the actual native
||| provisionOverlap bit. This is the elemDec version used by the scanner.
export
0 nativeOverlapWitness : {key : Type} -> (ke : DecEq key) -> (left, right : CoeffectSpec key) ->
  (0 overlaps : provisionOverlap @{ke} left right = True) -> SharedKey (dependencies left) (dependencies right)
nativeOverlapWitness {key} ke left right overlaps =
  case anyHitObserved (\item => elemDec @{ke} item (dependencies right)) (dependencies left) True overlaps Refl of
    MkAnyHit item inLeft accepted => MkSharedKey item inLeft (elemDecMember item (dependencies right) accepted)
  where
    0 elemDecMember : (item : key) -> (items : List key) ->
      (0 accepted : elemDec @{ke} item items = True) -> Elem item items
    elemDecMember item [] Refl impossible
    elemDecMember item (head :: tail) accepted = seen (decEq @{ke} item head) Refl
      where
        0 seen : (decision : Dec (item = head)) -> (0 actual : decEq @{ke} item head = decision) -> Elem item (head :: tail)
        seen (Yes equal) actual = replace {p = \x => Elem x (head :: tail)} (sym equal) Here
        seen (No different) actual = There (elemDecMember item tail (trans (sym unchanged) accepted))
          where
            0 unchanged : elemDec @{ke} item (head :: tail) = elemDec @{ke} item tail
            unchanged = rewrite actual in Refl
