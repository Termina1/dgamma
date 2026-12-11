module DGamma.L2R42NormalWord

import Builtin
import Prelude.Basics
import Prelude.Types
import Control.Relation
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Select
import DGamma.L2R42Synthesis
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Nat priority with a proof that each head is below every later actor.
||| The anchor itself is intentionally not part of this ordered segment.
public export
data RankedReleaseWord : List Nat -> Type where
  RankEnd : RankedReleaseWord []
  RankFirst : {first : Nat} -> {tail : List Nat} ->
    (0 minimal : {0 item : Nat} -> (0 present : Elem item tail) -> LTE first item) ->
    (0 remaining : RankedReleaseWord tail) -> RankedReleaseWord (first :: tail)

||| Executable ordered word and moves, with rankedness erased.
public export
record RankedRelease (sourceWord : List Nat) where
  constructor MkRankedRelease
  rankedActors : List Nat
  rankProgram : ReleaseOrder sourceWord rankedActors
  0 rankedWitness : RankedReleaseWord rankedActors

||| Insert by concrete Nat priority, constructing both the itinerary and
||| the lower-bound evidence from comparisons and actual retained members.
public export
insertRankedRelease : (actor : Nat) -> (word : List Nat) ->
  (0 ranked : RankedReleaseWord word) -> RankedRelease (actor :: word)
insertRankedRelease actor [] ranked =
  MkRankedRelease [actor] (OrderIdentity [actor]) (RankFirst (\none => absurd none) RankEnd)
insertRankedRelease actor (first :: tail) ranked = case isLTE actor first of
  Yes before => MkRankedRelease (actor :: first :: tail) (OrderIdentity (actor :: first :: tail))
    (RankFirst (\present => newMinimum before ranked present) ranked)
  No beyond => case insertRankedRelease actor tail (rankTail ranked) of
    MkRankedRelease inside move ok =>
      MkRankedRelease (first :: inside) (OrderThen (swapReleaseHeads actor first tail) (OrderBelow first move))
        (RankFirst (\seen => retainMinimum (lteSuccLeft (notLTEImpliesGT beyond)) ranked
          (originalOrderMember move seen)) ok)
  where
    0 rankTail : RankedReleaseWord (first :: tail) -> RankedReleaseWord tail
    rankTail (RankFirst _ ok) = ok
    0 newMinimum : {0 item : Nat} -> (0 before : LTE actor first) ->
      (0 ok : RankedReleaseWord (first :: tail)) -> (0 present : Elem item (first :: tail)) -> LTE actor item
    newMinimum before _ Here = before
    newMinimum before (RankFirst lower _) (There later) = transitive before (lower later)
    0 retainMinimum : {0 item : Nat} -> (0 after : LTE first actor) ->
      (0 ok : RankedReleaseWord (first :: tail)) -> (0 present : Elem item (actor :: tail)) -> LTE first item
    retainMinimum after _ Here = after
    retainMinimum _ (RankFirst lower _) (There later) = lower later

||| Insertion sort computes the remaining actor order; neither the
||| rankedness proof nor the permutation is a premise of the sort.
public export
rankReleaseWord : (word : List Nat) -> RankedRelease word
rankReleaseWord [] = MkRankedRelease [] (OrderIdentity []) RankEnd
rankReleaseWord (actor :: tail) = case rankReleaseWord tail of
  MkRankedRelease inner tailProgram innerRank => case insertRankedRelease actor inner innerRank of
    MkRankedRelease result insertProgram resultRank =>
      MkRankedRelease result (OrderThen (OrderBelow actor tailProgram) insertProgram) resultRank

||| The selected occurrence is removed once; the actual rest word is
||| ranked independently. There is no root target or replay here.
public export
record AnchoredReleaseWord (before : List Nat) (anchor : Nat) where
  constructor MkAnchoredReleaseWord
  unrankedPeers : List Nat
  anchorOccurrence : ReleasePick anchor before unrankedPeers
  rankedPeers : RankedRelease unrankedPeers

||| A caller specifies the held actor, not the destination word. It is
||| selected from the actual word; a missing actor is unsupported.
public export
planAnchoredRelease : (ne : DecEq Nat) -> (anchor : Nat) -> (before : List Nat) ->
  Maybe (AnchoredReleaseWord before anchor)
planAnchoredRelease ne anchor before = case pickRelease ne anchor before of
  No _ => Nothing
  Yes (actualRest ** selected) => Just (MkAnchoredReleaseWord actualRest selected (rankReleaseWord actualRest))

||| Compile the actual selected occurrence, rank the peers behind that
||| actor, then defer it to the last physical sibling release.
public export
anchoredReleaseScript : {before : List Nat} -> (anchor : Nat) -> (word : AnchoredReleaseWord before anchor) ->
  ReleaseOrder before (rankedActors (rankedPeers word) ++ [anchor])
anchoredReleaseScript anchor word = OrderThen (releasePickOrder anchor (anchorOccurrence word))
  (OrderThen (OrderBelow anchor (rankProgram (rankedPeers word))) (OrderRotate anchor (rankedActors (rankedPeers word))))

||| Read back the executable plan at a separately observed successful pick.
export
0 anchorPlanOnPick : (ne : DecEq Nat) -> (anchor : Nat) -> (before, remaining : List Nat) ->
  (picked : ReleasePick anchor before remaining) ->
  (0 observed : pickRelease ne anchor before = Yes (remaining ** picked)) ->
  planAnchoredRelease ne anchor before = Just (MkAnchoredReleaseWord remaining picked (rankReleaseWord remaining))
anchorPlanOnPick ne anchor before remaining picked observed = rewrite observed in Refl
