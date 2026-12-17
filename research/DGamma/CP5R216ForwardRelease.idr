module DGamma.CP5R216ForwardRelease

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5R216NativeReplayOrder
import DGamma.CP5R216NativeRelease
import DGamma.CP5R216DeletionOrder
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow any exact occurrence forward through an actual finite native
||| replay. The returned ordinal origin equals the source's physical ordinal;
||| same-action typing is derived and is not the reason that origin agrees.
export
0 forwardLocatedByReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, lo, hi : SystemState name key value world error} -> {source : Transitions first lo} -> {target : Transitions first hi} ->
  (run : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} -> (original : LocatedActionOccurrence action source) ->
  (reached : LocatedActionOccurrence action target **
    locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) reached) = locatedActionOrdinal original)
forwardLocatedByReplay {name} {key} {world} {error} {value} {source} {target} run {action} original =
  case o19ForwardFinitePhysical run (locatedActionOrdinal original) (releaseHitInBounds original) of
    MkO19ForwardPhysicalHit position (MkO19OccurrenceAt observed found at) origin =>
      refine observed found origin (samePhysicalOrdinalAction source (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) found) original origin)
  where
    0 refine : (observed : Action name key value world error) -> (found : LocatedActionOccurrence observed target) ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) found) = locatedActionOrdinal original ->
      observed = action -> (reached : LocatedActionOccurrence action target **
        locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) reached) = locatedActionOrdinal original)
    refine _ found origin Refl = (found ** origin)

||| Reflection as well as preservation on the same restricted real replay.
||| If the reached positions coincide, the sealed origin map agrees at that
||| position; if reversed, its strict Remove order lemma contradicts input.
export
0 reachedRemoveOrderFromOrigins :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, lo, hi : SystemState name key value world error} -> {source : Transitions first lo} -> {target : Transitions first hi} ->
  (run : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) -> RemovalOrderReplay run ->
  {a, b : name} -> (early : LocatedActionOccurrence (ORemove a) target) -> (late : LocatedActionOccurrence (ORemove b) target) ->
  LT (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) early))
     (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) late)) ->
  LT (locatedActionOrdinal early) (locatedActionOrdinal late)
reachedRemoveOrderFromOrigins run choices early late smaller =
  case isLTE (S (locatedActionOrdinal early)) (locatedActionOrdinal late) of
    Yes good => good
    No notAscending => case isLTE (S (locatedActionOrdinal late)) (locatedActionOrdinal early) of
      Yes descending => void (LTImpliesNotGTE smaller (lteSuccLeft (removalOrderAcrossReplay run choices late early descending)))
      No notDescending => void (succNotLTEpred
        (replace {p = LT (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) early))}
          (sym (o19FiniteOriginCongruent run early late (Control.Relation.antisymmetric (notLTImpliesGTE notDescending) (notLTImpliesGTE notAscending)))) smaller))

||| Forward producer for two concrete retained source removals. For a
||| deletion-free slice no caller supplies any target occurrence at all.
export
0 forwardOrderedRemovePair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, lo, hi : SystemState name key value world error} -> {source : Transitions first lo} -> {target : Transitions first hi} ->
  (run : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) -> RemovalOrderReplay run ->
  {a, b : name} -> (early : LocatedActionOccurrence (ORemove a) source) -> (late : LocatedActionOccurrence (ORemove b) source) ->
  LT (locatedActionOrdinal early) (locatedActionOrdinal late) ->
  (reachedEarly : LocatedActionOccurrence (ORemove a) target ** reachedLate : LocatedActionOccurrence (ORemove b) target **
    (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) reachedEarly) = locatedActionOrdinal early,
     locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) reachedLate) = locatedActionOrdinal late,
     LT (locatedActionOrdinal reachedEarly) (locatedActionOrdinal reachedLate)))
forwardOrderedRemovePair run choices early late order =
  case forwardLocatedByReplay run early of
    (reachedEarly ** earlyOrigin) => case forwardLocatedByReplay run late of
      (reachedLate ** lateOrigin) => (reachedEarly ** reachedLate **
        (earlyOrigin, lateOrigin, reachedRemoveOrderFromOrigins run choices reachedEarly reachedLate
          (replace {p = \n => LT n (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence run) reachedLate))} (sym earlyOrigin)
            (replace {p = LT (locatedActionOrdinal early)} (sym lateOrigin) order))))
