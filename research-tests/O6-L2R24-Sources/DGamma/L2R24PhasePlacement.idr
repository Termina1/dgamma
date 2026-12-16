module DGamma.L2R24PhasePlacement

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3AttachedGap
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R23MeasuredReach
import DGamma.L2R23TwoDelay
import DGamma.L2R24CompactFront
import DGamma.L2R24CompactPlacement
import DGamma.L2R24MeasuredIteration
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import Data.Nat
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The original result and the old placement/production member of precisely
||| its terminal witness. Only the birth-only grammar embedding is used.
public export
record PlacedPhaseFinish (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key)
  {initial, final : SystemState name key value world error} {trace : Transitions initial final}
  (source : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) (cut : Nat) where
  constructor MkPlacedPhaseFinish
  originalPhaseIteration : PhaseIterationResult name key world error value ne ke source
  oldTerminalPlacement : PlacedBundle name key world error value ne ke (iterationTrail originalPhaseIteration) cut
  0 productionTerminalMember : DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke
    (iterationTrace originalPhaseIteration) (representativeAction oldTerminalPlacement) (representativeOrdinal oldTerminalPlacement)

||| Reuse the actual compact cursor of the simultaneously measured path.
||| Its genuine ordered bundle, old iteration, phases, acceptance
||| dispositions and produced production occurrence share this terminal.
export
0 reachedPlacedPhaseFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, seed, second, third : name} ->
  {a, b, d : Component key value world error} ->
  {initial, boundary, first : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor a initial boundary) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor a base) ->
  {0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root a) boundary = Just (OInsertTag, first)} ->
  {0 skipSecond : (s : Nat) -> scanReleaseOrdinals ne ke b 0 s base = []} ->
  {0 skipThird : (s : Nat) -> scanReleaseOrdinals ne ke d 0 s base = []} ->
  (source : TwoBirthRun name key world error value ne ke second third actor b d 1 1 0 first) ->
  (reach : MeasuredTwoDelayReach name key world error value ne ke seed second third actor a b d
    base seedCheck skipSecond skipThird source) ->
  (0 before2 : Not (second = seed)) -> (0 before3a : Not (third = seed)) -> (0 before3b : Not (third = second)) ->
  (0 originalActive : supportedActiveAt @{ne} actor (runEnd source) = True) ->
  PlacedPhaseFinish name key world error value ne ke (measuredCursorTrail {seed} {seedComp = a} base seedCheck skipSecond skipThird source)
    (transitionCount (episodePrefixTrace episode))
reachedPlacedPhaseFinish {name} {key} {world} {error} {value} {ne} {ke} {actor} {seed} {second} {third}
  {a} {b} {d} {boundary} {first} episode base ready {seedCheck} {skipSecond} {skipThird} source reach before2 before3a before3b originalActive =
  MkPlacedPhaseFinish phase placement (productionBundleMember (placedMember placement))
  where
    0 compact : TwoBirthRun name key world error value ne ke second third actor b d 0 0 2 first
    compact = nextRun (moveThirdAgain (nativeMeasuredPath reach))
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root a) OInsertTag seedCheck)
        (twoRunTrace compact)))
    actual = measuredCursorTrail {seed} {seedComp = a} base seedCheck skipSecond skipThird compact
    0 original : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root a) OInsertTag seedCheck)
        (twoRunTrace source)))
    original = measuredCursorTrail {seed} {seedComp = a} base seedCheck skipSecond skipThird source
    0 measured : DistanceIteration ne ke original actual
    measured = measuredReachIteration {ne} {ke} {actor} {seed} {second} {third} {seedComp = a} {secondComp = b} {thirdComp = d}
      base ready {seedCheck} {skipSecond} {skipThird} source reach
    0 bits : scanFrontDisposition ne ke actual 0 False actual = (True, True)
    bits = compactCursorFrontBits {ne} {ke} {actor} {seed} {second} {third} {a} {b} {d}
      base ready seedCheck skipSecond skipThird compact before2 before3a before3b
    0 phase : PhaseIterationResult name key world error value ne ke original
    phase = MkPhaseIterationResult (runEnd compact)
      (appendTransitions (episodePrefixTrace episode) (MoreTransitions (Fired ne ke (OInsert seed Root a) OInsertTag seedCheck)
        (twoRunTrace compact))) actual measured (fst (snd (eachCursorObservation reach compact))) (iterationEndpoint measured)
      (MkFrontNormal True (cong fst bits) Refl) (MkForcedRootNeverRetired True (cong snd bits) Refl)
      (\item, member, forced => snd (snd (eachCursorObservation reach compact)) item member forced)
    0 placement : PlacedBundle name key world error value ne ke actual (transitionCount (episodePrefixTrace episode))
    placement = measuredReachPlaced {ne} {ke} {actor} {seed} {second} {third} {seedComp = a} {secondComp = b} {thirdComp = d}
      episode base ready {seedCheck} {skipSecond} {skipThird} reach originalActive
