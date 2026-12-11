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

||| Rearrange only the independently proved readiness at this same cut.
||| This function cannot manufacture native release steps.
export
0 reorderReadyRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner : name} -> {source : Registry name key value world error} ->
  {before, after : List name} -> ReleaseOrder before after ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source before ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source after
reorderReadyRoster (OrderIdentity _) roster = roster
reorderReadyRoster (OrderRotate _ _) (LeafRosterMore first fresh rest) = snocReadyRoster rest first fresh
reorderReadyRoster (OrderBelow _ move) (LeafRosterMore first fresh rest) =
  LeafRosterMore first (\member => fresh (originalOrderMember move member)) (reorderReadyRoster move rest)
reorderReadyRoster (OrderThen first next) roster = reorderReadyRoster next (reorderReadyRoster first roster)
