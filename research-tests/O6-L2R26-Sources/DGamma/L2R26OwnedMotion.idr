module DGamma.L2R26OwnedMotion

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
import DGamma.L2R6ForcedScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupPassage
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableReplay
import DGamma.L2R24CursorCuts
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native cut frames from the producer of a child-Retire/root-insert square.
||| Both frames use the same physical ordinal and preserve the original lookup.
public export
record OwnedRetirePair (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name)
  {initial, leftEnd, rightEnd : SystemState name key value world error}
  (left : Transitions initial leftEnd) (right : Transitions initial rightEnd) where
  constructor MkOwnedRetirePair
  selectedRoot : name
  selectedComponent : Component key value world error
  selectedSlot : Nat
  originalFrame : CursorCross name key world error value ne ke selectedRoot owner selectedComponent left selectedSlot
  reachedFrame : CursorBirth name key world error value ne ke selectedRoot selectedComponent right selectedSlot

||| Move the very same witnessed native cuts under a checked common prefix.
export
0 prefixOwnedRetirePair : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} ->
  {initial, start, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions start leftEnd} -> {right : Transitions start rightEnd} ->
  (pre : Transitions initial start) -> OwnedRetirePair name key world error value ne ke owner left right ->
  OwnedRetirePair name key world error value ne ke owner (appendTransitions pre left) (appendTransitions pre right)
prefixOwnedRetirePair pre (MkOwnedRetirePair root comp slot oldFrame newFrame) =
  MkOwnedRetirePair root comp (transitionCount pre + slot) (prefixCursorCross pre oldFrame) (prefixCursorBirth pre newFrame)

||| Native, composable hops with a stable grammar at every actual vertex.
||| The exact-one law below refers to the source structural sum, not the
||| historical rootDistance operator (identified separately if needed).
public export
data OwnedMotion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  StableSchedule ne ke owner eligible base n left -> StableSchedule ne ke owner eligible base n right -> Type where
  OwnedIdle : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
    {initial, boundary, first, ending : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
    {trace : Transitions first ending} -> (run : StableSchedule ne ke owner eligible base n trace) -> OwnedMotion run run
  OwnedHop : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
    {initial, boundary, first, before, via, afterState : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
    {old : Transitions first before} -> {middle : Transitions first via} -> {new : Transitions first afterState} ->
    {from : StableSchedule ne ke owner eligible base n old} -> {to : StableSchedule ne ke owner eligible base n new} ->
    (through : StableSchedule ne ke owner eligible base n middle) ->
    (0 cuts : OwnedRetirePair name key world error value ne ke owner old middle) ->
    (0 local : NativeRootPassage name key world error value old middle) ->
    (0 external : SameExternalOrchestration ne old middle) ->
    (0 endpoint : RegistryExtensional name key world error value ne before via) ->
    (0 exactOne : stableDelaySum from = S (stableDelaySum through)) ->
    OwnedMotion through to -> OwnedMotion from to

||| Literal path composition, with the intermediate schedule shared as an
||| index. No equality of separately evaluated traces is required.
export
0 appendOwnedMotion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, before, middle, ending : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
  {old : Transitions first before} -> {via : Transitions first middle} -> {new : Transitions first ending} ->
  {from : StableSchedule ne ke owner eligible base n old} ->
  {through : StableSchedule ne ke owner eligible base n via} -> {to : StableSchedule ne ke owner eligible base n new} ->
  OwnedMotion from through -> OwnedMotion through to -> OwnedMotion from to
appendOwnedMotion (OwnedIdle run) next = next
appendOwnedMotion (OwnedHop via cuts local external endpoint one more) next =
  OwnedHop via cuts local external endpoint one (appendOwnedMotion more next)

||| Prefix every hop with the same checked native edge, and derive rather
||| than request the exact descent law for this new whole cursor.
export
0 underOwnedHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n, m : Nat} ->
  {initial, boundary, first, mid, leftEnd, rightEnd : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {edge : Transition first mid} -> {left : Transitions mid leftEnd} -> {right : Transitions mid rightEnd} ->
  (frame : StableHead ne ke owner eligible base n m edge) ->
  {before : StableSchedule ne ke owner eligible base n left} -> {afterRun : StableSchedule ne ke owner eligible base n right} ->
  OwnedMotion before afterRun -> OwnedMotion (applyStableHead frame before) (applyStableHead frame afterRun)
underOwnedHead frame (OwnedIdle run) = OwnedIdle (applyStableHead frame run)
underOwnedHead {ne} {edge} frame {before} (OwnedHop via cuts local external endpoint one more) =
  OwnedHop (applyStableHead frame via) (prefixOwnedRetirePair (MoreTransitions edge NoTransitions) cuts)
    (frameNativePassage (MoreTransitions edge NoTransitions) local)
    (sameExternalAppendSpike ne (sameExternalOrchestrationReflexiveSpike ne (MoreTransitions edge NoTransitions)) external)
    endpoint (headPreservesOne frame before via one) (underOwnedHead frame more)

||| Keep the R25 native path and all its data; forget only the added cut frames.
export
0 forgetOwnership : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, before, ending : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
  {old : Transitions first before} -> {new : Transitions first ending} ->
  {from : StableSchedule ne ke owner eligible base n old} -> {to : StableSchedule ne ke owner eligible base n new} ->
  OwnedMotion from to -> StableMotion from to
forgetOwnership (OwnedIdle run) = StableIdle run
forgetOwnership (OwnedHop via cuts local external endpoint one more) =
  StableHop via local external endpoint one (forgetOwnership more)

||| The first remaining root now really is the next edge. Its residual
||| still contains all subsequent checked roots, including their delays.
public export
record ExposedOwnedBirth (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  {initial, boundary, first, oldEnd : SystemState name key value world error} {history : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (n : Nat) {old : Transitions first oldEnd}
  (source : StableSchedule ne ke owner eligible base (S n) old) where
  constructor MkExposedOwnedBirth
  firstRoot : name
  firstComponent : Component key value world error
  firstBorn : SystemState name key value world error
  exposedEnd : SystemState name key value world error
  0 firstCheck : checkedApplyAction @{ne} @{ke} (OInsert firstRoot Root firstComponent) first = Just (OInsertTag, firstBorn)
  0 firstNoRelease : (b : Nat) -> scanReleaseOrdinals ne ke firstComponent 0 b base = []
  0 firstForeign : Not (owner = firstRoot)
  0 firstSeparate : (child : name) -> eligible child -> Not (child = firstRoot)
  exposedSuffix : Transitions firstBorn exposedEnd
  exposedSchedule : StableSchedule ne ke owner eligible base n exposedSuffix
  firstExposure : OwnedMotion source
    (StableBirth {first} {mid = firstBorn} firstRoot firstComponent firstCheck firstNoRelease firstForeign firstSeparate exposedSchedule)
