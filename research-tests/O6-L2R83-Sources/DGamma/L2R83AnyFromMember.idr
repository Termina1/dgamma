module DGamma.L2R83AnyFromMember

import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.List
import Data.List.Elem
import DGamma.L2R7ObservedAny

%default total
%unbound_implicits off

||| Reassemble the real accumulator-based library any from one accepted
||| predicate at one actual member of its input list.
export
0 anyFromMember : {a : Type} -> (predicate : a -> Bool) ->
  {item : a} -> (items : List a) -> (0 member : Elem item items) ->
  (0 accepted : predicate item = True) -> any predicate items = True
anyFromMember predicate (item :: rest) Here accepted =
  trans (anyFoldObserved predicate rest (predicate item))
    (cong (\seen => seen || any predicate rest) accepted)
anyFromMember predicate (item :: rest) (There member) accepted =
  trans (anyFoldObserved predicate rest (predicate item))
    (trans (cong (\seen => predicate item || seen) (anyFromMember predicate rest member accepted))
      (orTrueTrue (predicate item)))
