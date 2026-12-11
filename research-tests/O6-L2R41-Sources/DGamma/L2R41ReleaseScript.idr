module DGamma.L2R41ReleaseScript

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseRoster
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Word-order instructions only: no states, desired traces, endpoint
||| relations or guard evidence is carried by a script.
public export
data ReleaseOrder : {name : Type} -> List name -> List name -> Type where
  OrderIdentity : {name : Type} -> (word : List name) -> ReleaseOrder word word
  OrderRotate : {name : Type} -> (head : name) -> (tail : List name) -> ReleaseOrder (head :: tail) (tail ++ [head])
  OrderBelow : {name : Type} -> {before, after : List name} ->
    (head : name) -> ReleaseOrder before after -> ReleaseOrder (head :: before) (head :: after)
  OrderThen : {name : Type} -> {before, inside, after : List name} ->
    ReleaseOrder before inside -> ReleaseOrder inside after -> ReleaseOrder before after

||| Each moved occurrence comes from the original word. Used to retain
||| distinctness under a common native head, not as evidence of a swap.
export
0 originalOrderMember : {name : Type} -> {0 n : name} -> {before, after : List name} ->
  ReleaseOrder before after -> (0 present : Elem n after) -> Elem n before
originalOrderMember (OrderIdentity _) member = member
originalOrderMember (OrderRotate a tail) member = case splitSnocMember tail member of
  Left oldMember => There oldMember
  Right appended => replace {p = \n => Elem n (a :: tail)} (sym appended) Here
originalOrderMember (OrderBelow _ move) Here = Here
originalOrderMember (OrderBelow _ move) (There member) = There (originalOrderMember move member)
originalOrderMember (OrderThen first next) member = originalOrderMember first (originalOrderMember next member)
