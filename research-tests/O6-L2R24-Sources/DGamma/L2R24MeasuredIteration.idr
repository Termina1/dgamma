module DGamma.L2R24MeasuredIteration

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23MeasuredReach
import DGamma.L2R23TwoDelay
import DGamma.L2R23TwoDelayMeasure
import DGamma.L2R23TwoDelayPhases
import DGamma.L2R24CursorCuts
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The exact cursor reification used by the A26 simultaneous path and
||| observations. This abbreviation is not a second run of an evaluator.
public export
0 measuredCursorTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, second, third, owner : name} ->
  {seedComp, secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {initial, boundary, first : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []) ->
  (0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []) ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
    (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) (twoRunTrace run)))
measuredCursorTrail {ne} {ke} {seed} {seedComp} base seedCheck skipSecond skipThird run =
  orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck (twoRunObservation base skipSecond skipThird run)

||| Upgrade one of the jointly produced moves. Local frames come from the
||| source/target cursor inspections, and are prefixed at the SAME checked
||| history and seed as the native motion, not at an arbitrary `pre`.
export
0 admitMeasuredCursorStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, second, third, owner, root : name} ->
  {seedComp, secondComp, thirdComp, comp : Component key value world error} -> {p, q, r, p', q', r', slot : Nat} ->
  {initial, boundary, first : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []) ->
  (0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []) ->
  (left : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  (step : TwoRunStep name key world error value ne ke second third owner secondComp thirdComp p' q' r'
    (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) NoTransitions))
    (appendTransitions (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) NoTransitions)) (twoRunTrace left))) ->
  (oldCut : CursorCross name key world error value ne ke root owner comp (twoRunTrace left) slot) ->
  (newCut : CursorBirth name key world error value ne ke root comp (twoRunTrace (nextRun step)) slot) ->
  (remaining : Nat) ->
  (0 beforeLaw : totalDistance ne ke (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird left) = S remaining) ->
  (0 afterLaw : totalDistance ne ke (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird (nextRun step)) = remaining) ->
  AdmittedDistanceMove name key world error value ne ke (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird left)
    (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird (nextRun step))
admitMeasuredCursorStep {name} {key} {world} {error} {value} {ne} {ke} {seed} {owner} {root} {seedComp} {comp} {slot}
  {initial} {boundary} {first} {history} base ready seedCheck skipSecond skipThird left step oldCut newCut remaining beforeLaw afterLaw =
  admitCursorFrames (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird left)
    (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird (nextRun step))
    (fst (frameAtCommonSeed history seedEdge left step)) framedOld framedNew each remaining beforeLaw afterLaw (nextEndpoint step)
  where
    0 seedEdge : Transition boundary first
    seedEdge = Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck
    0 shortSeed : Transitions boundary first
    shortSeed = MoreTransitions seedEdge NoTransitions
    0 prior : Transitions initial first
    prior = appendTransitions history shortSeed
    0 framedOld : CursorCross name key world error value ne ke root owner comp
      (appendTransitions history (MoreTransitions seedEdge (twoRunTrace left))) (transitionCount prior + slot)
    framedOld = replace {p = \run => CursorCross name key world error value ne ke root owner comp run (transitionCount prior + slot)}
      (appendTransitionsAssociative history shortSeed (twoRunTrace left)) (prefixCursorCross prior oldCut)
    0 framedNew : CursorBirth name key world error value ne ke root comp
      (appendTransitions history (MoreTransitions seedEdge (twoRunTrace (nextRun step)))) (transitionCount prior + slot)
    framedNew = replace {p = \run => CursorBirth name key world error value ne ke root comp run (transitionCount prior + slot)}
      (appendTransitionsAssociative history shortSeed (twoRunTrace (nextRun step))) (prefixCursorBirth prior newCut)
    0 each : (entry : RootCatalogEntry name key world error value) -> (0 appears : Elem entry
      (scanRootCatalog 0 (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird left))) ->
      ForcedOnTrace ne ke (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird left) (catalogOrdinal entry)
    each entry appears = fst (arbitraryGroupPhases {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
      base ready seedCheck (twoRunObservation base skipSecond skipThird left) entry appears)

||| The three original admitted moves on the three genuinely produced
||| adjacent pairs. No comparison to an independently evaluated path, and
||| all scalar transitions come from the SAME A26 cursor witness.
export
0 measuredReachIteration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, seed, second, third : name} ->
  {seedComp, secondComp, thirdComp : Component key value world error} ->
  {initial, boundary, first : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke actor seedComp base) ->
  {0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)} ->
  {0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []} ->
  {0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []} ->
  (source : TwoBirthRun name key world error value ne ke second third actor secondComp thirdComp 1 1 0 first) ->
  (reach : MeasuredTwoDelayReach name key world error value ne ke seed second third actor seedComp secondComp thirdComp
    base seedCheck skipSecond skipThird source) ->
  DistanceIteration ne ke (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird source)
    (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird (nextRun (moveThirdAgain (nativeMeasuredPath reach))))
measuredReachIteration {name} {key} {world} {error} {value} {ne} {ke} {actor} {seed} {second} {third}
  {seedComp} {secondComp} {thirdComp} {first} base ready {seedCheck} {skipSecond} {skipThird} source reach =
  IterationMove firstAdmitted (IterationMove secondAdmitted (IterationMove thirdAdmitted (IterationDone (measuredCursorTrail {seed} {seedComp}
    base seedCheck skipSecond skipThird (nextRun (moveThirdAgain (nativeMeasuredPath reach)))))))
  where
    0 cursor1 : TwoBirthRun name key world error value ne ke second third actor secondComp thirdComp 0 2 0 first
    cursor1 = nextRun (moveSecond (nativeMeasuredPath reach))
    0 cursor2 : TwoBirthRun name key world error value ne ke second third actor secondComp thirdComp 0 1 1 first
    cursor2 = nextRun (moveThirdOnce (nativeMeasuredPath reach))
    0 cursor3 : TwoBirthRun name key world error value ne ke second third actor secondComp thirdComp 0 0 2 first
    cursor3 = nextRun (moveThirdAgain (nativeMeasuredPath reach))
    0 firstAdmitted : AdmittedDistanceMove name key world error value ne ke
      (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird source)
      (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird cursor1)
    firstAdmitted = admitMeasuredCursorStep {seed} {seedComp} {root = second} {comp = secondComp}
      base ready seedCheck skipSecond skipThird source (moveSecond (nativeMeasuredPath reach))
      (secondCursorCross source) (secondCursorBirth cursor1) 2
      (fst (snd (eachCursorObservation reach source))) (fst (snd (eachCursorObservation reach cursor1)))
    0 secondAdmitted : AdmittedDistanceMove name key world error value ne ke
      (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird cursor1)
      (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird cursor2)
    secondAdmitted = admitMeasuredCursorStep {seed} {seedComp} {root = third} {comp = thirdComp}
      base ready seedCheck skipSecond skipThird cursor1 (moveThirdOnce (nativeMeasuredPath reach))
      (thirdCursorCross cursor1) (thirdCursorBirth cursor2) 1
      (fst (snd (eachCursorObservation reach cursor1))) (fst (snd (eachCursorObservation reach cursor2)))
    0 thirdAdmitted : AdmittedDistanceMove name key world error value ne ke
      (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird cursor2)
      (measuredCursorTrail {seed} {seedComp} base seedCheck skipSecond skipThird cursor3)
    thirdAdmitted = admitMeasuredCursorStep {seed} {seedComp} {root = third} {comp = thirdComp}
      base ready seedCheck skipSecond skipThird cursor2 (moveThirdAgain (nativeMeasuredPath reach))
      (thirdCursorCross cursor2) (thirdCursorBirth cursor3) 0
      (fst (snd (eachCursorObservation reach cursor2))) (fst (snd (eachCursorObservation reach cursor3)))
