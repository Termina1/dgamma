module DGamma.R269LocatePrefix

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.R269RetapeOrdinal

%default total
%unbound_implicits off

||| Restrict a located occurrence to the prefix of this actual tape cut.
||| The rejected suffix case is strictly outside the supplied bound.
public export
0 r269LocatePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, middle, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (front : Transitions initial middle) -> (tail : Transitions middle final) ->
  (0 split : appendTransitions front tail = tape) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request tape) ->
  LT (locatedActionOrdinal hit) (transitionCount front) ->
  (local : LocatedActionOccurrence request front ** locatedActionOrdinal hit = locatedActionOrdinal local)
r269LocatePrefix {name} {key} {world} {error} {value} front tail split {request} hit earlier =
  read (replace {p = LocatedActionOccurrence request} (sym split) hit) (r269RetapeOrdinal (sym split) hit)
  where
    0 read : (sameHit : LocatedActionOccurrence request (appendTransitions front tail)) ->
      locatedActionOrdinal sameHit = locatedActionOrdinal hit ->
      (local : LocatedActionOccurrence request front ** locatedActionOrdinal hit = locatedActionOrdinal local)
    read sameHit sameAt = case deletionLocatedAppendClassification front tail sameHit of
      DeletionLocatedInLeft local at => (local ** trans (sym sameAt) at)
      DeletionLocatedInRight local at => void (LTImpliesNotGTE earlier
        (replace {p = LTE (transitionCount front)} (trans (sym at) sameAt) (lteAddRight (transitionCount front))))
