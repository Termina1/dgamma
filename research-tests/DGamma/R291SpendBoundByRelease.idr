module DGamma.R291SpendBoundByRelease

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R264LocatedBodyAlignment
import DGamma.R264RegistrationRow
import DGamma.R288OriginalPaperAt
import DGamma.R291NonlifeBoundsSpent
import DGamma.R291ReadBundleRelease

%default total
%unbound_implicits off

||| On a nonempty original right bundle, bound the serial spent width by
||| its actual first root's earlier child removal, keeping the offset and
||| shared-provision witness. This also applies to a purported full width.
public export
0 r291SpendBoundByRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  {cut, next : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> (head : Transition cut next) ->
  (tail : Transitions next (blockEnd block)) ->
  appendTransitions core (MoreTransitions head tail) = blockBody block ->
  OrderedForcedRootBundle nameEq owner core [] (MoreTransitions head tail) ->
  (spent : Nat) -> All (R288OriginalPaperAt block) (iterateN spent S (transitionCount (traceBeforeBlock block))) ->
  (root : name ** component : Component key value world error **
   row : R264RegistrationRow nameEq keyEq root Root component head **
   release : AttachedRelease name key world error value nameEq owner core component **
   hit : LocatedActionOccurrence (ORemove (releasedChild release)) source **
    (actionBeforeState hit = actionBeforeState (releaseOccurrence release),
     transitionCount (traceBeforeBlock block) + S (locatedActionOrdinal (releaseOccurrence release)) = locatedActionOrdinal hit,
     LTE spent (S (locatedActionOrdinal (releaseOccurrence release))),
     LT (S (locatedActionOrdinal (releaseOccurrence release))) (S (transitionCount core))))
r291SpendBoundByRelease {name} {key} {world} {error} {value}
    nameEq keyEq block aligned core head tail exact ordered spent roster =
  case alignedAppendSplit core (MoreTransitions head tail)
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym exact) (r264LocatedBodyAlignment block aligned)) of
    (_, bundleAligned) => case r291ReadBundleRelease nameEq keyEq block core head tail exact bundleAligned ordered of
      (root ** component ** row ** release ** hit ** (sameState, at, beforeBundle)) =>
        (root ** component ** row ** release ** hit ** (sameState, at,
          r291NonlifeBoundsSpent block spent (S (locatedActionOrdinal (releaseOccurrence release)))
            roster hit at (cong isLifecycleAction (locatedAction hit)), beforeBundle))
