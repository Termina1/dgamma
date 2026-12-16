module DGamma.L2R25StablePhase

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
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 wholeStableTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, seed : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {rest : Transitions first last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  StableSchedule ne ke owner eligible base n rest ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
    (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) rest))
wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run =
  orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck (observeStableSchedule run)

||| Each vertex gets the complete structural phase family from its actual
||| cut/seed/schedule, not from a target-side assumption that a move works.
export
0 stableOnReleaseFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, seed : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} ->
  {initial, boundary, first, leftEnd, rightEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  {from : StableSchedule ne ke owner eligible base n left} -> {to : StableSchedule ne ke owner eligible base n right} ->
  (moves : StableMotion from to) -> RetirePhasePath ne ke (stableMotionLength moves)
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck from)
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck to)
stableOnReleaseFrame {ne} {ke} {seed} {seedComp} base ready seedCheck (StableIdle run) =
  RetirePathAtCut (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run)
    (\item, member, forced => snd (arbitraryGroupPhases {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
      base ready seedCheck (observeStableSchedule run) item member))
stableOnReleaseFrame {name} {key} {world} {error} {value} {ne} {ke} {owner} {seed} {seedComp}
  {boundary} {first} {history} {left} base ready seedCheck {from} (StableHop {middle} through local external endpoint one more) =
  case alignNativeMotion (appendTransitionsAssociative history seedOnly left) (appendTransitionsAssociative history seedOnly middle)
    (frameNativePassage (appendTransitions history seedOnly) local,
      sameExternalAppendSpike ne (sameExternalOrchestrationReflexiveSpike ne (appendTransitions history seedOnly)) external) of
    (framed, ordered) => RetirePathAdvance framed ordered endpoint
      (\item, member, forced => snd (arbitraryGroupPhases {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
        base ready seedCheck (observeStableSchedule from) item member))
      (stableOnReleaseFrame {ne} {ke} {owner} {seed} {seedComp} base ready seedCheck more)
  where
    0 seedOnly : Transitions boundary first
    seedOnly = MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) NoTransitions

||| Whole-trace order and final lookup/world equality between the actual
||| first and last framed vertices. The same relation ropes the real hops.
export
0 framedPathAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {n : Nat} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  {source : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old} ->
  {terminal : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new} ->
  RetirePhasePath ne ke n source terminal ->
  (SameExternalOrchestration ne old new, RegistryExtensional name key world error value ne oldEnd newEnd)
framedPathAgreement {ne} {old} (RetirePathAtCut trail phases) =
  (sameExternalOrchestrationReflexiveSpike ne old, MkRegistryExtensional Refl (\_ => Refl))
framedPathAgreement {ne} (RetirePathAdvance passage external endpoint phases later) = case framedPathAgreement later of
  (laterExternal, laterEndpoint) => (sameExternalOrchestrationTransitiveSpike ne external laterExternal,
    extensionalTransitive endpoint laterEndpoint)
