module DGamma.R274BlockOpeningCoordinate

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorTrace
import DGamma.CP4RecoverySelectedStep
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R247LocatedCheckedEquation
import DGamma.R268CompareAt
import DGamma.R269LocalHit
import DGamma.R269ReadLocalHit
import DGamma.R272BlockBodySplit
import DGamma.R272OwnerLifeBlockBounds

%default total
%unbound_implicits off

||| Native Begin provenance does identify the authoritative block's
||| start: the exteriors have no selected lifecycle and the installed
||| body cannot admit another Begin. No corresponding end law follows.
public export
0 r274BlockOpeningCoordinate : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (hit : LocatedActionOccurrence (LBegin owner) tape) -> locatedActionOrdinal hit = transitionCount (traceBeforeBlock block)
r274BlockOpeningCoordinate {nameEq} {keyEq} {owner} block aligned hit =
  check (r272OwnerLifeBlockBounds block hit Refl Refl)
    (r268CompareAt (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal hit))
  where
    0 check : (LTE (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal hit),
      LT (locatedActionOrdinal hit) (transitionCount (prefixToBlockOpening block) + transitionCount (blockBody block))) ->
      Either (LT (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal hit))
        (Either (transitionCount (traceBeforeBlock block) = locatedActionOrdinal hit)
          (LT (locatedActionOrdinal hit) (transitionCount (traceBeforeBlock block)))) ->
      locatedActionOrdinal hit = transitionCount (traceBeforeBlock block)
    check (_, upper) (Left inside) = void (reject (r269ReadLocalHit (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block)
      (r272BlockBodySplit block) hit (replace {p = \at => LTE at (locatedActionOrdinal hit)}
        (sym (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block)))) inside) upper))
      where
        0 reject : R269LocalHit (prefixToBlockOpening block) (blockBody block) hit -> Void
        reject local = beginCannotInstalled nameEq keyEq owner (actionBeforeState hit) (actionAfterState hit)
          (transitionTag (locatedTransition hit)) (checkedActionProjects nameEq keyEq (LBegin owner)
            (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit))
            (r247LocatedCheckedEquation nameEq keyEq aligned hit))
          (replace {p = \s => installedAt @{nameEq} owner s = True} (sym (localBefore local))
            (installedOccurrenceSource (splitInstalledAtOccurrence (locatedTransition (localHit local))
              (blockBody block) (blockBodyInstalled block) (o19LocatedMember (localHit local)))))
    check (lower, _) (Right atOrEarlier) = earlier lower atOrEarlier
      where
        0 earlier : LTE (transitionCount (traceBeforeBlock block)) (locatedActionOrdinal hit) ->
          Either (transitionCount (traceBeforeBlock block) = locatedActionOrdinal hit)
            (LT (locatedActionOrdinal hit) (transitionCount (traceBeforeBlock block))) ->
          locatedActionOrdinal hit = transitionCount (traceBeforeBlock block)
        earlier _ (Left exact) = sym exact
        earlier lower (Right outside) = void (LTImpliesNotGTE outside lower)
