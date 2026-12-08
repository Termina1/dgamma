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
