module DGamma.L2R26DistanceIteration

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23TwoDelay
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R6Iteration
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R23GroupPassage
import DGamma.L2R24CursorCuts
import DGamma.L2R25StablePhase
import DGamma.L2R25StableMeasure
import DGamma.L2R26OwnedMotion
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Convert exact physical framing equations into transport of the two
||| source-owned cut frames, without touching registry or edge witnesses.
export
0 alignOwnedRetirePair : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left, alignedLeft : Transitions initial leftEnd} -> {right, alignedRight : Transitions initial rightEnd} ->
  (0 oldExact : left = alignedLeft) -> (0 newExact : right = alignedRight) ->
  OwnedRetirePair name key world error value ne ke owner left right ->
  OwnedRetirePair name key world error value ne ke owner alignedLeft alignedRight
alignOwnedRetirePair Refl Refl cuts = cuts

||| Admit the actual move on the original release history plus seed. The
||| linked producer frames supply the real lookup and both checked guards;
||| catalog completeness identifies the old birth's genuine forced ordinal.
export
0 admitOwnedReleaseHop : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, seed : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} ->
  {initial, boundary, first, leftEnd, rightEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (from : StableSchedule ne ke owner eligible base n left) -> (to : StableSchedule ne ke owner eligible base n right) ->
  (0 cuts : OwnedRetirePair name key world error value ne ke owner left right) ->
  (0 local : NativeRootPassage name key world error value left right) ->
  (0 endpoint : RegistryExtensional name key world error value ne leftEnd rightEnd) ->
  (0 one : stableDelaySum from = S (stableDelaySum to)) ->
  AdmittedDistanceMove name key world error value ne ke
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck from)
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck to)
admitOwnedReleaseHop {name} {key} {world} {error} {value} {ne} {ke} {owner} {seed} {seedComp} {initial} {boundary} {first} {history} {left} {right}
  base ready seedCheck from to cuts local endpoint one = case alignOwnedRetirePair oldSplit newSplit (prefixOwnedRetirePair common cuts) of
    MkOwnedRetirePair root comp slot oldFrame newFrame =>
      admitCursorFrames oldTrail newTrail framed oldFrame newFrame each (stableDelaySum to)
        (trans (stableScalarExact {ne} {ke} {owner} {seed} {seedComp} base ready seedCheck from) one)
        (stableScalarExact {ne} {ke} {owner} {seed} {seedComp} base ready seedCheck to) endpoint
  where
    0 seedOnly : Transitions boundary first
    seedOnly = MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) NoTransitions
    0 common : Transitions initial first
    common = appendTransitions history seedOnly
    0 oldSplit : appendTransitions common left = appendTransitions history (appendTransitions seedOnly left)
    oldSplit = appendTransitionsAssociative history seedOnly left
    0 newSplit : appendTransitions common right = appendTransitions history (appendTransitions seedOnly right)
    newSplit = appendTransitionsAssociative history seedOnly right
    0 oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions history (appendTransitions seedOnly left))
    oldTrail = wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck from
    0 newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions history (appendTransitions seedOnly right))
    newTrail = wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck to
    0 framed : NativeRootPassage name key world error value (appendTransitions history (appendTransitions seedOnly left))
      (appendTransitions history (appendTransitions seedOnly right))
    framed = replace {p = \run => NativeRootPassage name key world error value (appendTransitions history (appendTransitions seedOnly left)) run}
      newSplit (replace {p = \run => NativeRootPassage name key world error value run (appendTransitions common right)} oldSplit
        (frameNativePassage common local))
    0 each : (entry : RootCatalogEntry name key world error value) -> (0 appears : Elem entry (scanRootCatalog 0 oldTrail)) ->
      ForcedOnTrace ne ke oldTrail (catalogOrdinal entry)
    each entry appears = fst (arbitraryGroupPhases {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
      base ready seedCheck (observeStableSchedule from) entry appears)

||| Original finite iteration on the literal vertices of the generated owned path.
export
0 ownedDistanceIteration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, seed : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} ->
  {initial, boundary, first, leftEnd, rightEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  {from : StableSchedule ne ke owner eligible base n left} -> {to : StableSchedule ne ke owner eligible base n right} ->
  OwnedMotion from to -> DistanceIteration ne ke
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck from)
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck to)
ownedDistanceIteration {ne} {ke} {seed} {seedComp} base ready seedCheck (OwnedIdle run) =
  IterationDone (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run)
ownedDistanceIteration {ne} {ke} {owner} {seed} {seedComp} base ready seedCheck {from}
  (OwnedHop through cuts local external endpoint one more) = IterationMove
    (admitOwnedReleaseHop {ne} {ke} {owner} {seed} {seedComp} base ready seedCheck from through cuts local endpoint one)
    (ownedDistanceIteration {ne} {ke} {owner} {seed} {seedComp} base ready seedCheck more)
