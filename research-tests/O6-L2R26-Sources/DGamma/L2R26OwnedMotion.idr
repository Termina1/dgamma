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

||| The chosen adjacent move uses the actual native square. Transfer the
||| Retire to immediately after this root and replay EVERY later edge.
||| No surviving root ever loses its source-only exclusion of that child.
export
0 crossOwnedBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, waitEnd, born, oldEnd : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {rest : Transitions born oldEnd} ->
  (edge : StableDelay name key world error value ne ke owner eligible first waitEnd) ->
  (root : name) -> (comp : Component key value world error) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) waitEnd = Just (OInsertTag, born)) ->
  (0 noRelease : (b : Nat) -> scanReleaseOrdinals ne ke comp 0 b base = []) ->
  (0 foreign : Not (owner = root)) -> (0 separate : (child : name) -> eligible child -> Not (child = root)) ->
  (later : StableSchedule ne ke owner eligible base n rest) ->
  ExposedOwnedBirth name key world error value ne ke owner eligible base n
    (StableWait edge (StableBirth {first = waitEnd} {mid = born} root comp checked noRelease foreign separate later))
crossOwnedBirth {name} {key} {world} {error} {value} ne ke {owner} {eligible} {n} {base} {first} {waitEnd} {born} {rest}
  edge root comp checked noRelease foreign separate later = carry
    (swapForeignRetire ne ke root owner comp (selectStableDelay foreign separate edge) checked)
  where
    0 sourceRun : StableSchedule ne ke owner eligible base (S n)
      (MoreTransitions (delayEdge edge) (MoreTransitions (Fired {before = waitEnd} {afterState = born} ne ke (OInsert root Root comp) OInsertTag checked) rest))
    sourceRun = StableWait edge (StableBirth {first = waitEnd} {mid = born} root comp checked noRelease foreign separate later)
    0 finish : (pair : RootRetireSwap name key world error value ne ke root owner comp {oldEnd = born} (selectStableDelay foreign separate edge)) ->
      StableReplay name key world error value ne ke owner eligible {current = swappedLocalEnd pair} base n later ->
      ExposedOwnedBirth name key world error value ne ke owner eligible base n sourceRun
    finish pair copy = case nativeRetireSquareFrame ne ke root owner comp NoTransitions
      (selectStableDelay foreign separate edge) checked pair
      (observedGroupTrail (observeStableSchedule later)) (observedGroupTrail (observeStableSchedule (copiedStable copy)))
      (trans (trailChainWord (observedGroupTrail (observeStableSchedule later)))
        (trans (copiedWord copy) (sym (trailChainWord (observedGroupTrail (observeStableSchedule (copiedStable copy)))))))
      (copiedExternal copy) of
      (native, external) => MkExposedOwnedBirth root comp (earlyRootState pair) (copiedEnd copy)
        (swappedRootCheck pair) noRelease foreign separate
        (MoreTransitions (delayEdge late) (copiedTrace copy)) remaining
        (OwnedHop reached cuts native external (copiedEndpoint copy) one (OwnedIdle reached))
      where
        0 late : StableDelay name key world error value ne ke owner eligible (earlyRootState pair) (swappedLocalEnd pair)
        late = stabilizeForeign (swappedRetire pair) (replace {p = eligible} (sym (swappedChildExact pair)) (childEligible edge))
        0 remaining : StableSchedule ne ke owner eligible base n (MoreTransitions (delayEdge late) (copiedTrace copy))
        remaining = StableWait late (copiedStable copy)
        0 reached : StableSchedule ne ke owner eligible base (S n)
          (MoreTransitions (Fired {before = first} {afterState = earlyRootState pair} ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck pair))
            (MoreTransitions (delayEdge late) (copiedTrace copy)))
        reached = StableBirth {first} {mid = earlyRootState pair} root comp (swappedRootCheck pair) noRelease foreign separate remaining
        0 cuts : OwnedRetirePair name key world error value ne ke owner
          (MoreTransitions (delayEdge edge) (MoreTransitions (Fired {before = waitEnd} {afterState = born} ne ke (OInsert root Root comp) OInsertTag checked) rest))
          (MoreTransitions (Fired {before = first} {afterState = earlyRootState pair} ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck pair))
            (MoreTransitions (delayEdge late) (copiedTrace copy)))
        cuts = MkOwnedRetirePair root comp 0
          (MkCursorCross first waitEnd born NoTransitions (selectStableDelay foreign separate edge) rest checked Refl Refl)
          (MkCursorBirth first (earlyRootState pair) NoTransitions (MoreTransitions (delayEdge late) (copiedTrace copy))
            (swappedRootCheck pair) Refl Refl)
        0 one : stableDelaySum sourceRun = S (stableDelaySum reached)
        one = trans (waitSum edge (StableBirth {first = waitEnd} {mid = born} root comp checked noRelease foreign separate later))
          (trans (cong (S n +) (birthSum {first = waitEnd} {mid = born} root comp checked noRelease foreign separate later))
            (cong S (trans (cong (n +) (copiedStableSum copy))
              (trans (sym (waitSum late (copiedStable copy)))
                (sym (birthSum {first} {mid = earlyRootState pair} root comp (swappedRootCheck pair) noRelease foreign separate remaining))))))
    0 carry : (pair : RootRetireSwap name key world error value ne ke root owner comp {oldEnd = born} (selectStableDelay foreign separate edge)) ->
      ExposedOwnedBirth name key world error value ne ke owner eligible base n sourceRun
    carry pair = finish pair (replayStableSchedule ne ke (swappedLocalEnd pair) later (swappedLocalEndpoint pair)
      (checkedActionTargetValid ne ke (ORetire (retiredChild (swappedRetire pair))) (earlyRootState pair)
        (swappedLocalEnd pair) ORetireTag (retireChecked (swappedRetire pair))))

||| Structural recursion follows exactly the prefix before the first birth.
||| StableWait first exposes a birth on its actual suffix, then pulls it
||| left one more slot, leaving that Retire in the returned residual.
export
0 exposeOwnedBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, oldEnd : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {old : Transitions first oldEnd} ->
  (source : StableSchedule ne ke owner eligible base (S n) old) ->
  ExposedOwnedBirth name key world error value ne ke owner eligible base n source
exposeOwnedBirth ne ke (StableBirth {mid} {last} {rest} root comp checked noRelease foreign separate later) =
  MkExposedOwnedBirth root comp mid last checked noRelease foreign separate rest later
    (OwnedIdle (StableBirth root comp checked noRelease foreign separate later))
exposeOwnedBirth ne ke (StableWait edge more) = case exposeOwnedBirth ne ke more of
  MkExposedOwnedBirth root comp born end checked noRelease foreign separate rest remaining inner =>
    case crossOwnedBirth ne ke edge root comp checked noRelease foreign separate remaining of
      MkExposedOwnedBirth movedRoot movedComp early final copyCheck copyRelease copyForeign copySeparate tail suffix outer =>
        MkExposedOwnedBirth movedRoot movedComp early final copyCheck copyRelease copyForeign copySeparate tail suffix
          (appendOwnedMotion (underOwnedHead (WaitHead edge) inner) outer)

||| Constructed compact terminal and the path reaching THAT terminal.
public export
record OwnedCompaction (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  {initial, boundary, first, oldEnd : SystemState name key value world error} {history : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (n : Nat) {old : Transitions first oldEnd} (source : StableSchedule ne ke owner eligible base n old) where
  constructor MkOwnedCompaction
  ownedEnd : SystemState name key value world error
  ownedTrace : Transitions first ownedEnd
  ownedSchedule : StableSchedule ne ke owner eligible base n ownedTrace
  ownedShape : CompactStable ownedSchedule
  ownedPath : OwnedMotion source ownedSchedule

||| Stable compaction, left to right. At S n, expose the first actual birth,
||| then hold it fixed while recursing on precisely the n later births.
||| The inner recursion follows the source Wait spine; the outer recursion
||| consumes one birth. There is no caller-supplied fuel or decrease oracle.
export
0 compactOwned : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, oldEnd : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {old : Transitions first oldEnd} ->
  (n : Nat) -> (source : StableSchedule ne ke owner eligible base n old) ->
  OwnedCompaction name key world error value ne ke owner eligible base n source
compactOwned ne ke {oldEnd} {old} Z source = MkOwnedCompaction oldEnd old source (CompactDelayTail source) (OwnedIdle source)
compactOwned ne ke {first} (S n) source = case exposeOwnedBirth ne ke source of
  MkExposedOwnedBirth root comp born end checked noRelease foreign separate rest residual expose =>
    case compactOwned ne ke n residual of
      MkOwnedCompaction terminal lastTrace lastRun shape path => MkOwnedCompaction terminal
        (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag checked) lastTrace)
        (StableBirth {first} {mid = born} root comp checked noRelease foreign separate lastRun)
        (CompactKeepBirth {first} {mid = born} root comp checked noRelease foreign separate lastRun shape)
        (appendOwnedMotion expose (underOwnedHead (BirthHead {first} {mid = born} root comp checked noRelease foreign separate) path))
