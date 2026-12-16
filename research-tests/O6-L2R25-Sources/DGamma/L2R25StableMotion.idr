module DGamma.L2R25StableMotion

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
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend the common physical prefix of a crossing. Both splits are
||| transported by checked append associativity; suffix traces stay literal.
export
0 frameNativePassage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  (pre : Transitions initial first) -> NativeRootPassage name key world error value left right ->
  NativeRootPassage name key world error value (appendTransitions pre left) (appendTransitions pre right)
frameNativePassage pre move = MkNativeRootPassage (passageRoot move) (passageComponent move) (passageCrossed move)
  (passageSource move) (passageOldMiddle move) (passageOldLocalEnd move) (passageNewMiddle move) (passageNewLocalEnd move)
  (appendTransitions pre (passagePrefix move)) (passageOldCross move) (passageOldRoot move)
  (passageNewRoot move) (passageNewCross move) (passageOldTail move) (passageNewTail move)
  (passageOldTailTrail move) (passageNewTailTrail move) (passageOldCrossAction move) (passageNewCrossAction move)
  (passageOldRootAction move) (passageNewRootAction move)
  (trans (appendTransitionsAssociative pre (passagePrefix move)
     (MoreTransitions (passageOldCross move) (MoreTransitions (passageOldRoot move) (passageOldTail move))))
    (cong (appendTransitions pre) (passageOldSplit move)))
  (trans (appendTransitionsAssociative pre (passagePrefix move)
     (MoreTransitions (passageNewRoot move) (MoreTransitions (passageNewCross move) (passageNewTail move))))
    (cong (appendTransitions pre) (passageNewSplit move))) (passageTailWord move)

||| Native, composable hops with a stable grammar at every actual vertex.
||| The exact-one law below refers to the source structural sum, not the
||| historical rootDistance operator (identified separately if needed).
public export
data StableMotion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  StableSchedule ne ke owner eligible base n left -> StableSchedule ne ke owner eligible base n right -> Type where
  StableIdle : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
    {initial, boundary, first, ending : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
    {trace : Transitions first ending} -> (run : StableSchedule ne ke owner eligible base n trace) -> StableMotion run run
  StableHop : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
    {initial, boundary, first, before, via, afterState : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
    {old : Transitions first before} -> {middle : Transitions first via} -> {new : Transitions first afterState} ->
    {from : StableSchedule ne ke owner eligible base n old} -> {to : StableSchedule ne ke owner eligible base n new} ->
    (through : StableSchedule ne ke owner eligible base n middle) ->
    (0 local : NativeRootPassage name key world error value old middle) ->
    (0 external : SameExternalOrchestration ne old middle) ->
    (0 endpoint : RegistryExtensional name key world error value ne before via) ->
    (0 exactOne : stableDelaySum from = S (stableDelaySum through)) ->
    StableMotion through to -> StableMotion from to

||| Literal path composition, with the intermediate schedule shared as an
||| index. No equality of separately evaluated traces is required.
export
0 appendStableMotion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, before, middle, ending : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
  {old : Transitions first before} -> {via : Transitions first middle} -> {new : Transitions first ending} ->
  {from : StableSchedule ne ke owner eligible base n old} ->
  {through : StableSchedule ne ke owner eligible base n via} -> {to : StableSchedule ne ke owner eligible base n new} ->
  StableMotion from through -> StableMotion through to -> StableMotion from to
appendStableMotion (StableIdle run) next = next
appendStableMotion (StableHop via local external endpoint one more) next =
  StableHop via local external endpoint one (appendStableMotion more next)

||| Compose the observed whole external order and the actual endpoint
||| relation, rather than compare reified evaluation results.
export
0 stableMotionAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, before, ending : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
  {old : Transitions first before} -> {new : Transitions first ending} ->
  {from : StableSchedule ne ke owner eligible base n old} -> {to : StableSchedule ne ke owner eligible base n new} ->
  StableMotion from to -> (SameExternalOrchestration ne old new, RegistryExtensional name key world error value ne before ending)
stableMotionAgreement {ne} {old} (StableIdle run) =
  (sameExternalOrchestrationReflexiveSpike ne old, MkRegistryExtensional Refl (\_ => Refl))
stableMotionAgreement {ne} (StableHop via local external endpoint one more) = case stableMotionAgreement more of
  (sameLater, endLater) => (sameExternalOrchestrationTransitiveSpike ne external sameLater, extensionalTransitive endpoint endLater)

||| One physical edge held fixed while a motion occurs to its right. The
||| head is a concrete source constructor, not an arbitrary frame/decrease.
public export
data StableHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (eligible : name -> Type) ->
  {initial, boundary : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history ->
  Nat -> Nat -> {first, mid : SystemState name key value world error} -> Transition first mid -> Type where
  WaitHead : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
    {initial, boundary, first, mid : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
    (edge : StableDelay name key world error value ne ke owner eligible first mid) ->
    StableHead ne ke owner eligible base n n (delayEdge edge)
  BirthHead : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
    {initial, boundary, first, mid : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
    (root : name) -> (comp : Component key value world error) ->
    (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) first = Just (OInsertTag, mid)) ->
    (0 noRelease : (b : Nat) -> scanReleaseOrdinals ne ke comp 0 b base = []) ->
    (0 foreign : Not (owner = root)) -> (0 separate : (child : name) -> eligible child -> Not (child = root)) ->
    StableHead ne ke owner eligible base n (S n) (Fired {before = first} {afterState = mid} ne ke (OInsert root Root comp) OInsertTag checked)

public export
0 applyStableHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n, m : Nat} ->
  {initial, boundary, first, mid, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {edge : Transition first mid} -> {tail : Transitions mid last} ->
  StableHead ne ke owner eligible base n m edge -> StableSchedule ne ke owner eligible base n tail ->
  StableSchedule ne ke owner eligible base m (MoreTransitions edge tail)
applyStableHead (WaitHead edge) tail = StableWait edge tail
applyStableHead (BirthHead root comp checked noRelease foreign separate) tail = StableBirth root comp checked noRelease foreign separate tail

||| Holding the same earlier delay fixed adds the SAME number of later
||| births on each side. Holding an earlier birth fixed adds no delay.
export
0 headPreservesOne : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n, m : Nat} ->
  {initial, boundary, first, mid, leftEnd, rightEnd : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {edge : Transition first mid} -> {left : Transitions mid leftEnd} -> {right : Transitions mid rightEnd} ->
  (frame : StableHead ne ke owner eligible base n m edge) ->
  (before : StableSchedule ne ke owner eligible base n left) -> (afterRun : StableSchedule ne ke owner eligible base n right) ->
  stableDelaySum before = S (stableDelaySum afterRun) ->
  stableDelaySum (applyStableHead frame before) = S (stableDelaySum (applyStableHead frame afterRun))
headPreservesOne {n} (WaitHead edge) before afterRun one = trans (waitSum edge before)
  (trans (cong (n +) one) (trans (sym (plusSuccRightSucc n (stableDelaySum afterRun))) (cong S (sym (waitSum edge afterRun)))))
headPreservesOne {first} {mid} (BirthHead root comp checked noRelease foreign separate) before afterRun one =
  trans (birthSum {first} {mid} root comp checked noRelease foreign separate before)
    (trans one (cong S (sym (birthSum {first} {mid} root comp checked noRelease foreign separate afterRun))))

||| Prefix every hop with the same checked native edge, and derive rather
||| than request the exact descent law for this new whole cursor.
export
0 underStableHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n, m : Nat} ->
  {initial, boundary, first, mid, leftEnd, rightEnd : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {edge : Transition first mid} -> {left : Transitions mid leftEnd} -> {right : Transitions mid rightEnd} ->
  (frame : StableHead ne ke owner eligible base n m edge) ->
  {before : StableSchedule ne ke owner eligible base n left} -> {afterRun : StableSchedule ne ke owner eligible base n right} ->
  StableMotion before afterRun -> StableMotion (applyStableHead frame before) (applyStableHead frame afterRun)
underStableHead frame (StableIdle run) = StableIdle (applyStableHead frame run)
underStableHead {ne} {edge} frame {before} (StableHop via local external endpoint one more) =
  StableHop (applyStableHead frame via) (frameNativePassage (MoreTransitions edge NoTransitions) local)
    (sameExternalAppendSpike ne (sameExternalOrchestrationReflexiveSpike ne (MoreTransitions edge NoTransitions)) external)
    endpoint (headPreservesOne frame before via one) (underStableHead frame more)

||| Forget only the singled-out root of the local square. The same source
||| class can be transferred by the square's exact child-label observation.
public export
0 stabilizeForeign : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {eligible : name -> Type} ->
  {start, end : SystemState name key value world error} ->
  (step : ForeignRetire name key world error value ne ke root owner start end) ->
  (0 member : eligible (retiredChild step)) -> StableDelay name key world error value ne ke owner eligible start end
stabilizeForeign step member = MkStableDelay (retiredChild step) (retiredPayload step) member
  (retireFound step) (retireParent step) (retireSourceValid step) (retireChecked step)

||| The first remaining root now really is the next edge. Its residual
||| still contains all subsequent checked roots, including their delays.
public export
record ExposedGroupBirth (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  {initial, boundary, first, oldEnd : SystemState name key value world error} {history : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (n : Nat) {old : Transitions first oldEnd}
  (source : StableSchedule ne ke owner eligible base (S n) old) where
  constructor MkExposedGroupBirth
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
  firstExposure : StableMotion source
    (StableBirth {first} {mid = firstBorn} firstRoot firstComponent firstCheck firstNoRelease firstForeign firstSeparate exposedSchedule)

||| The chosen adjacent move uses the actual native square. Transfer the
||| Retire to immediately after this root and replay EVERY later edge.
||| No surviving root ever loses its source-only exclusion of that child.
export
0 crossStableBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  ExposedGroupBirth name key world error value ne ke owner eligible base n
    (StableWait edge (StableBirth {first = waitEnd} {mid = born} root comp checked noRelease foreign separate later))
crossStableBirth {name} {key} {world} {error} {value} ne ke {owner} {eligible} {n} {base} {first} {waitEnd} {born} {rest}
  edge root comp checked noRelease foreign separate later = carry
    (swapForeignRetire ne ke root owner comp (selectStableDelay foreign separate edge) checked)
  where
    0 sourceRun : StableSchedule ne ke owner eligible base (S n)
      (MoreTransitions (delayEdge edge) (MoreTransitions (Fired {before = waitEnd} {afterState = born} ne ke (OInsert root Root comp) OInsertTag checked) rest))
    sourceRun = StableWait edge (StableBirth {first = waitEnd} {mid = born} root comp checked noRelease foreign separate later)
    0 finish : (pair : RootRetireSwap name key world error value ne ke root owner comp {oldEnd = born} (selectStableDelay foreign separate edge)) ->
      StableReplay name key world error value ne ke owner eligible {current = swappedLocalEnd pair} base n later ->
      ExposedGroupBirth name key world error value ne ke owner eligible base n sourceRun
    finish pair copy = case nativeRetireSquareFrame ne ke root owner comp NoTransitions
      (selectStableDelay foreign separate edge) checked pair
      (observedGroupTrail (observeStableSchedule later)) (observedGroupTrail (observeStableSchedule (copiedStable copy)))
      (trans (trailChainWord (observedGroupTrail (observeStableSchedule later)))
        (trans (copiedWord copy) (sym (trailChainWord (observedGroupTrail (observeStableSchedule (copiedStable copy)))))))
      (copiedExternal copy) of
      (native, external) => MkExposedGroupBirth root comp (earlyRootState pair) (copiedEnd copy)
        (swappedRootCheck pair) noRelease foreign separate
        (MoreTransitions (delayEdge late) (copiedTrace copy)) remaining
        (StableHop reached native external (copiedEndpoint copy) one (StableIdle reached))
      where
        0 late : StableDelay name key world error value ne ke owner eligible (earlyRootState pair) (swappedLocalEnd pair)
        late = stabilizeForeign (swappedRetire pair) (replace {p = eligible} (sym (swappedChildExact pair)) (childEligible edge))
        0 remaining : StableSchedule ne ke owner eligible base n (MoreTransitions (delayEdge late) (copiedTrace copy))
        remaining = StableWait late (copiedStable copy)
        0 reached : StableSchedule ne ke owner eligible base (S n)
          (MoreTransitions (Fired {before = first} {afterState = earlyRootState pair} ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck pair))
            (MoreTransitions (delayEdge late) (copiedTrace copy)))
        reached = StableBirth {first} {mid = earlyRootState pair} root comp (swappedRootCheck pair) noRelease foreign separate remaining
        0 one : stableDelaySum sourceRun = S (stableDelaySum reached)
        one = trans (waitSum edge (StableBirth {first = waitEnd} {mid = born} root comp checked noRelease foreign separate later))
          (trans (cong (S n +) (birthSum {first = waitEnd} {mid = born} root comp checked noRelease foreign separate later))
            (cong S (trans (cong (n +) (copiedStableSum copy))
              (trans (sym (waitSum late (copiedStable copy)))
                (sym (birthSum {first} {mid = earlyRootState pair} root comp (swappedRootCheck pair) noRelease foreign separate remaining))))))
    0 carry : (pair : RootRetireSwap name key world error value ne ke root owner comp {oldEnd = born} (selectStableDelay foreign separate edge)) ->
      ExposedGroupBirth name key world error value ne ke owner eligible base n sourceRun
    carry pair = finish pair (replayStableSchedule ne ke (swappedLocalEnd pair) later (swappedLocalEndpoint pair)
      (checkedActionTargetValid ne ke (ORetire (retiredChild (swappedRetire pair))) (earlyRootState pair)
        (swappedLocalEnd pair) ORetireTag (retireChecked (swappedRetire pair))))

||| Structural recursion follows exactly the prefix before the first birth.
||| StableWait first exposes a birth on its actual suffix, then pulls it
||| left one more slot, leaving that Retire in the returned residual.
export
0 exposeStableBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, oldEnd : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {old : Transitions first oldEnd} ->
  (source : StableSchedule ne ke owner eligible base (S n) old) ->
  ExposedGroupBirth name key world error value ne ke owner eligible base n source
exposeStableBirth ne ke (StableBirth {mid} {last} {rest} root comp checked noRelease foreign separate later) =
  MkExposedGroupBirth root comp mid last checked noRelease foreign separate rest later
    (StableIdle (StableBirth root comp checked noRelease foreign separate later))
exposeStableBirth ne ke (StableWait edge more) = case exposeStableBirth ne ke more of
  MkExposedGroupBirth root comp born end checked noRelease foreign separate rest remaining inner =>
    case crossStableBirth ne ke edge root comp checked noRelease foreign separate remaining of
      MkExposedGroupBirth movedRoot movedComp early final copyCheck copyRelease copyForeign copySeparate tail suffix outer =>
        MkExposedGroupBirth movedRoot movedComp early final copyCheck copyRelease copyForeign copySeparate tail suffix
          (appendStableMotion (underStableHead (WaitHead edge) inner) outer)

public export
0 stableMotionLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, before, ending : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
  {old : Transitions first before} -> {new : Transitions first ending} ->
  {from : StableSchedule ne ke owner eligible base n old} -> {to : StableSchedule ne ke owner eligible base n new} ->
  StableMotion from to -> Nat
stableMotionLength (StableIdle run) = 0
stableMotionLength (StableHop via local external endpoint one more) = S (stableMotionLength more)
