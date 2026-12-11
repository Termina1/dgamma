module DGamma.L2R42RosterOrder

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseRoster
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Synthesis
import DGamma.L2R42Distinct
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The converse to R41's originalOrderMember: each source occurrence
||| is mapped to a real member of the returned word.
export
0 returnedOrderMember : {name : Type} -> {0 item : name} -> {before, after : List name} ->
  ReleaseOrder before after -> (0 present : Elem item before) -> Elem item after
returnedOrderMember (OrderIdentity _) present = present
returnedOrderMember {name} (OrderRotate head tail) present = throughRotation tail present
  where
    0 throughRotation : {0 query : name} -> (word : List name) -> (0 member : Elem query (head :: word)) -> Elem query (word ++ [head])
    throughRotation [] Here = Here
    throughRotation [] (There absent) = absurd absent
    throughRotation (_ :: later) Here = There (throughRotation later Here)
    throughRotation (_ :: _) (There Here) = Here
    throughRotation (_ :: later) (There (There further)) = There (throughRotation later (There further))
returnedOrderMember (OrderBelow _ _) Here = Here
returnedOrderMember (OrderBelow _ move) (There present) = There (returnedOrderMember move present)
returnedOrderMember (OrderThen first next) present = returnedOrderMember next (returnedOrderMember first present)

||| Every instruction preserves the distinct-source-word invariant.
export
0 orderPreservesDistinct : {name : Type} -> {before, after : List name} ->
  ReleaseOrder before after -> (0 distinct : DistinctReleaseWord before) -> DistinctReleaseWord after
orderPreservesDistinct (OrderIdentity _) distinct = distinct
orderPreservesDistinct {name} (OrderRotate head tail) (DistinctCons absent others) = snocDistinct tail others absent
  where
    0 snocDistinct : (word : List name) -> (0 unique : DistinctReleaseWord word) ->
      (0 fresh : Not (Elem head word)) -> DistinctReleaseWord (word ++ [head])
    snocDistinct [] DistinctNil _ = DistinctCons absurd DistinctNil
    snocDistinct (first :: rest) (DistinctCons firstFresh suffixUnique) fresh =
      DistinctCons (\seen => case splitSnocMember rest seen of
        Left old => firstFresh old
        Right exact => fresh (replace {p = \item => Elem item (first :: rest)} exact Here))
        (snocDistinct rest suffixUnique (\seen => fresh (There seen)))
orderPreservesDistinct (OrderBelow _ move) (DistinctCons absent others) =
  DistinctCons (\seen => absent (originalOrderMember move seen)) (orderPreservesDistinct move others)
orderPreservesDistinct (OrderThen first next) unique = orderPreservesDistinct next (orderPreservesDistinct first unique)

||| Read the already checked held leaf at the computed occurrence.
||| Align the observed roster head first, then inspect the selection.
export
0 readyAtReleasePick : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner, anchor : name} -> {source : Registry name key value world error} ->
  {before, remaining : List name} -> ReleasePick anchor before remaining ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source before ->
  ReadyLeaf name key world error value ne owner anchor source
readyAtReleasePick selected (LeafRosterMore ready _ others) = case selected of
  PickFront => ready
  PickSkip _ inner => readyAtReleasePick inner others

||| Remove the sampled occurrence from the source-cut readiness roster;
||| each kept item is still distinct by the inverse membership map.
export
0 remainingReadyRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner, anchor : name} -> {source : Registry name key value world error} ->
  {before, remaining : List name} -> ReleasePick anchor before remaining ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source before ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source remaining
remainingReadyRoster PickFront (LeafRosterMore _ _ others) = others
remainingReadyRoster (PickSkip _ selected) (LeafRosterMore ready apart others) =
  LeafRosterMore ready (\member => apart (pickedRetainedMember selected member)) (remainingReadyRoster selected others)

||| Read distinctness from the real ready roster, not from a destination.
export
0 rosterDistinctWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner : name} -> {source : Registry name key value world error} ->
  {word : List name} -> LeafRoster {name} {key} {world} {error} {value} ne owner source word -> DistinctReleaseWord word
rosterDistinctWord LeafRosterEnd = DistinctNil
rosterDistinctWord (LeafRosterMore _ absent others) = DistinctCons (\seen => absent seen) (rosterDistinctWord others)
