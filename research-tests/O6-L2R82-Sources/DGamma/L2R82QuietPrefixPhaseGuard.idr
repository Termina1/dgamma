module DGamma.L2R82QuietPrefixPhaseGuard

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10PhaseScan
import DGamma.L2R74QuietExtension
import DGamma.L2R81QuietPrefixPhaseRelease
import DGamma.L2R82QuietPrefixEventAt

%default total
%unbound_implicits off

||| Transfer the actual event-observation guard of phaseAnchorSeedCheck,
||| including its rejection branches. Only a seen actor uses phase history.
export
0 quietPrefixPhaseGuard : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, pivot, final : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {whole : Transitions first final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (slot : Nat) -> (0 early : LT slot (transitionCount past)) ->
  maybe False (\event => maybe False (\actor => phaseReleaseCheck ne actor 0 slot False (phaseEvents ne full)) (fst event))
    (head' (drop slot (phaseEvents ne full))) =
  maybe False (\event => maybe False (\actor => phaseReleaseCheck ne actor 0 slot False (phaseEvents ne base)) (fst event))
    (head' (drop slot (phaseEvents ne base)))
quietPrefixPhaseGuard {name} {ne} region base full slot early =
  trans (cong fullGuard (quietPrefixEventAt region base full slot early))
    (atSeen (head' (drop slot (phaseEvents ne base))))
  where
    fullGuard : Maybe (Maybe name, Bool) -> Bool
    fullGuard = maybe False (\event => maybe False (\actor => phaseReleaseCheck ne actor 0 slot False (phaseEvents ne full)) (fst event))

    baseGuard : Maybe (Maybe name, Bool) -> Bool
    baseGuard = maybe False (\event => maybe False (\actor => phaseReleaseCheck ne actor 0 slot False (phaseEvents ne base)) (fst event))

    0 atSeen : (event : Maybe (Maybe name, Bool)) -> fullGuard event = baseGuard event
    atSeen Nothing = Refl
    atSeen (Just (Nothing, _)) = Refl
    atSeen (Just (Just actor, _)) = quietPrefixPhaseRelease region base full actor slot early
