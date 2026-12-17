module DGamma.R291ReadBundleRelease

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R264FirstBundleRoot
import DGamma.R264ReadFirstBundleRoot
import DGamma.R264RegistrationRow
import DGamma.R291LiftCoreOccurrence

%default total
%unbound_implicits off

||| With empty prior history, a nonempty selected bundle has a checked
||| first Root and its actual ChildOf removal with a shared provision.
||| Keep the release's original hit, pre-state, and opening-inclusive rank.
public export
0 r291ReadBundleRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {cut, next : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> (head : Transition cut next) ->
  (tail : Transitions next (blockEnd block)) ->
  appendTransitions core (MoreTransitions head tail) = blockBody block ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions head tail) ->
  OrderedForcedRootBundle nameEq owner core [] (MoreTransitions head tail) ->
  (root : name ** component : Component key value world error **
   row : R264RegistrationRow nameEq keyEq root Root component head **
   release : AttachedRelease name key world error value nameEq owner core component **
   hit : LocatedActionOccurrence (ORemove (releasedChild release)) source **
    (actionBeforeState hit = actionBeforeState (releaseOccurrence release),
     transitionCount (traceBeforeBlock block) + S (locatedActionOrdinal (releaseOccurrence release)) = locatedActionOrdinal hit,
     LT (S (locatedActionOrdinal (releaseOccurrence release))) (S (transitionCount core))))
r291ReadBundleRelease nameEq keyEq block core head tail exact aligned ordered =
  case r264ReadFirstBundleRoot nameEq keyEq aligned ordered of
    R264FirstBundleRead root component row release _ _ =>
      case r291LiftCoreOccurrence block core (MoreTransitions head tail) exact (releaseOccurrence release) of
        (hit ** (stateExact, _, at)) =>
          (root ** component ** row ** release ** hit ** (stateExact, at, LTESucc (o19LocatedOrdinalBound (releaseOccurrence release))))
