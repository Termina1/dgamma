module DGamma.L2R23MeasuredReach

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22GroupMeasure
import DGamma.L2R22SelectedObservations
import DGamma.L2R23GroupRanks
import DGamma.L2R23TwoDelay
import DGamma.L2R23TwoDelayMeasure
import DGamma.L2R23TwoDelayPhases
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The same three checked native passages and an actual cursor law, not
||| proof identity between separate normalizer calls. The law observes all
||| physical coordinates and the original scalar, and has the full phase
||| family; at the actual compact cursor p=q=0, it certifies terminal zero.
public export
record MeasuredTwoDelayReach (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (seed, second, third, owner : name)
  (seedComp, secondComp, thirdComp : Component key value world error)
  {initial, boundary, first : SystemState name key value world error} {history : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first))
  (0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = [])
  (0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = [])
  (source : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp 1 1 0 first) where
  constructor MkMeasuredTwoDelayReach
  nativeMeasuredPath : TwoDelayPath name key world error value ne ke second third owner secondComp thirdComp
    (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) NoTransitions)) source
  0 eachCursorObservation : {p, q, r : Nat} ->
    (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
    (map (\entry => rootDistance ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
        base seedCheck (twoRunObservation base skipSecond skipThird run)) (catalogOrdinal entry))
        (scanRootCatalog 0 (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
          base seedCheck (twoRunObservation base skipSecond skipThird run))) = [0,p,q+p],
     totalDistance ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
       base seedCheck (twoRunObservation base skipSecond skipThird run)) = p + (q + p),
     RetireSchedulePhaseFamily ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
       base seedCheck (twoRunObservation base skipSecond skipThird run)))

||| Build the shared measured terminal from the original checked two-delay
||| cursor. Neither scalar witnesses, phases, nor terminal guards are inputs.
export
0 constructMeasuredTwoDelay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed, second, third, owner : name) ->
  (seedComp, secondComp, thirdComp : Component key value world error) ->
  {initial, boundary, first : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []) ->
  (0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []) ->
  (source : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp 1 1 0 first) ->
  (0 separate : Not (lastDelayChild (beforeSecondRun source) = third)) -> (0 foreignThird : Not (owner = third)) ->
  MeasuredTwoDelayReach name key world error value ne ke seed second third owner seedComp secondComp thirdComp
    base seedCheck skipSecond skipThird source
constructMeasuredTwoDelay {name} {key} {world} {error} {value} ne ke seed second third owner seedComp secondComp thirdComp
  {history} base ready seedCheck skipSecond skipThird source separate foreignThird =
  MkMeasuredTwoDelayReach (followTwoDelays ne ke second third owner secondComp thirdComp
    (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) NoTransitions))
    source separate foreignThird) (\run => law run)
  where
    0 law : {p, q, r : Nat} ->
      (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
      (map (\entry => rootDistance ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
          base seedCheck (twoRunObservation base skipSecond skipThird run)) (catalogOrdinal entry))
          (scanRootCatalog 0 (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
            base seedCheck (twoRunObservation base skipSecond skipThird run))) = [0,p,q+p],
       totalDistance ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
         base seedCheck (twoRunObservation base skipSecond skipThird run)) = p + (q + p),
       RetireSchedulePhaseFamily ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
         base seedCheck (twoRunObservation base skipSecond skipThird run)))
    law run = case (twoDelayDistances {ne} {ke} {seed} {second} {third} {owner} {seedComp} {secondComp} {thirdComp}
      base ready seedCheck skipSecond skipThird run) of
      (vector, scalar) => (vector, scalar, twoDelayCursorPhases {ne} {ke} {seed} {second} {third} {owner} {seedComp}
        {secondComp} {thirdComp} base ready seedCheck skipSecond skipThird run)
