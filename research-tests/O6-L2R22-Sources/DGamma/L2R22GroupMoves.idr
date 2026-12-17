module DGamma.L2R22GroupMoves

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
import DGamma.L2R5CurrentCut
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R11WordInventory
import DGamma.L2R18NativePassage
import DGamma.L2R18ReleaseInterval
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireProgress
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import DGamma.L2R21Group
import DGamma.L2R21GroupTerminal
import DGamma.L2R22Admitted
import DGamma.L2R22GroupMeasure
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The literal passage reuses the native pair and suffix kernel, through
||| the exact first-root prefix and associativity of the transition chain.
||| Keep its two decompositions as fields, so the common source stays visible.
export
0 groupMoveLiteralPassage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {m : Nat} ->
  {initial, boundary, afterFirst, cut, oldBefore, oldMiddle, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst cut} -> {post : Transitions oldMiddle oldEnd} ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (crossed : ForeignRetire name key world error value nameEq keyEq later owner cut oldBefore) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) oldBefore = Just (OInsertTag, oldMiddle)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  (kernel : RetirePassageKernel name key world error value nameEq keyEq later owner nextComp m {oldLocalEnd = oldMiddle} crossed after) ->
  NativeRootPassage name key world error value
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions (appendTransitions past (MoreTransitions (foreignRetireEdge crossed) NoTransitions))
        (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post))))
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions past (MoreTransitions
        (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (swappedRootCheck (alternatePair kernel)))
        (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel)))))))
groupMoveLiteralPassage {nameEq} {keyEq} {seed} {later} {firstComp} {nextComp} {m}
  {boundary} {afterFirst} {cut} {oldBefore} {oldMiddle} {pre} {past} {post}
  firstCheck crossed nextCheck after kernel =
  MkNativeRootPassage later nextComp (ORetire (retiredChild crossed)) cut oldBefore oldMiddle
    (earlyRootState (alternatePair kernel)) (swappedLocalEnd (alternatePair kernel))
    (appendTransitions pre (MoreTransitions firstEdge past)) (foreignRetireEdge crossed) oldRoot newRoot lateRetire
    post (replayedRetireTrace (alternateSuffix kernel)) (retireSpineTrail after) (retireSpineTrail (replayedRetireRun (alternateSuffix kernel)))
    Refl (cong ORetire (swappedChildExact (alternatePair kernel))) Refl Refl
    (trans (appendTransitionsAssociative pre (MoreTransitions firstEdge past) (MoreTransitions (foreignRetireEdge crossed) oldAfter))
      (cong (\remaining => appendTransitions pre (MoreTransitions firstEdge remaining))
        (sym (appendTransitionsAssociative past (MoreTransitions (foreignRetireEdge crossed) NoTransitions) oldAfter))))
    (appendTransitionsAssociative pre (MoreTransitions firstEdge past)
      newAfter)
    (replayedRetireWord (alternateSuffix kernel))
  where
    0 firstEdge : Transition boundary afterFirst
    firstEdge = Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck
    0 oldRoot : Transition oldBefore oldMiddle
    oldRoot = Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck
    0 oldAfter : Transitions oldBefore oldEnd
    oldAfter = MoreTransitions oldRoot post
    0 newRoot : Transition cut (earlyRootState (alternatePair kernel))
    newRoot = Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (swappedRootCheck (alternatePair kernel))
    0 lateRetire : Transition (earlyRootState (alternatePair kernel)) (swappedLocalEnd (alternatePair kernel))
    lateRetire = foreignRetireEdge (swappedRetire (alternatePair kernel))
    0 newAfter : Transitions cut (replayedRetireEnd (alternateSuffix kernel))
    newAfter = MoreTransitions newRoot (MoreTransitions lateRetire (replayedRetireTrace (alternateSuffix kernel)))

||| The crossed occurrence and the old group's second position are adjacent
||| in the actual prefix, independent of which suffix follows the pair.
export
0 groupCrossingPosition : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, boundary, afterFirst, cut, oldBefore : SystemState name key value world error} ->
  (pre : Transitions initial boundary) -> (firstEdge : Transition boundary afterFirst) ->
  (past : Transitions afterFirst cut) -> (crossedEdge : Transition cut oldBefore) ->
  transitionCount (appendTransitions past (MoreTransitions crossedEdge NoTransitions)) + S (transitionCount pre + 0) =
    S (transitionCount (appendTransitions pre (MoreTransitions firstEdge past)))
groupCrossingPosition pre firstEdge past crossedEdge =
  trans (cong (\count => count + S (transitionCount pre + 0))
    (trans (releaseAppendCount past (MoreTransitions crossedEdge NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount past) Z)) (cong S (plusZeroRightNeutral (transitionCount past))))))
  (cong S (trans (cong (\count => transitionCount past + S count) (plusZeroRightNeutral (transitionCount pre)))
    (trans (sym (plusSuccRightSucc (transitionCount past) (transitionCount pre)))
      (trans (cong S (plusCommutative (transitionCount past) (transitionCount pre)))
        (trans (plusSuccRightSucc (transitionCount pre) (transitionCount past))
          (sym (releaseAppendCount pre (MoreTransitions firstEdge past))))))))

||| Exact next and previous totals on the two actual native checked schedules.
||| The input count is obtained from the retirement spine, not a measure law
||| asserted about the kernel or an arbitrary chronological swap.
export
0 nativeGroupPassageMeasures : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, afterFirst, cut, oldBefore, oldMiddle, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst cut} -> {post : Transitions oldMiddle oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (earlier : RetireSpine nameEq keyEq later owner n past) ->
  (crossed : ForeignRetire name key world error value nameEq keyEq later owner cut oldBefore) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) oldBefore = Just (OInsertTag, oldMiddle)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  (kernel : RetirePassageKernel name key world error value nameEq keyEq later owner nextComp m {oldLocalEnd = oldMiddle} crossed after) ->
  (totalDistance nameEq keyEq (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireSnoc earlier crossed) nextCheck after) = S n,
   totalDistance nameEq keyEq (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck earlier (swappedRootCheck (alternatePair kernel))
       (prependRetireSpine (swappedRetire (alternatePair kernel)) (replayedRetireRun (alternateSuffix kernel)))) = n)
nativeGroupPassageMeasures {name} {key} {world} {error} {value} {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} {n} {afterFirst} {oldBefore} {pre} {past}
  base ready skipNext firstCheck earlier crossed nextCheck after kernel =
  (snd (snd (groupDistancesAtCut nameEq keyEq (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireSnoc earlier crossed) nextCheck after)
    seedEntry (MkRootCatalogEntry (transitionCount oldPast + S seedAt) later nextComp) cutAt (S n)
    (groupForcingFromRelease base ready skipNext firstCheck (RetireSnoc earlier crossed) nextCheck after)
    seedEquation (cong2 (+) (fst (retireSpineScans nameEq keyEq nextComp 0 0 (RetireSnoc earlier crossed))) (cong S seedEquation)))),
   snd (snd (groupDistancesAtCut nameEq keyEq (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck earlier (swappedRootCheck (alternatePair kernel))
       (prependRetireSpine (swappedRetire (alternatePair kernel)) (replayedRetireRun (alternateSuffix kernel))))
    seedEntry (MkRootCatalogEntry (transitionCount past + S seedAt) later nextComp) cutAt n
    (groupForcingFromRelease base ready skipNext firstCheck earlier (swappedRootCheck (alternatePair kernel))
       (prependRetireSpine (swappedRetire (alternatePair kernel)) (replayedRetireRun (alternateSuffix kernel))))
    seedEquation (cong2 (+) (fst (retireSpineScans nameEq keyEq nextComp 0 0 earlier)) (cong S seedEquation)))))
  where
    0 oldPast : Transitions afterFirst oldBefore
    oldPast = appendTransitions past (MoreTransitions (foreignRetireEdge crossed) NoTransitions)
    0 seedAt : Nat
    seedAt = transitionCount pre + 0
    0 seedEntry : RootCatalogEntry name key world error value
    seedEntry = MkRootCatalogEntry seedAt seed firstComp
    0 cutAt : Nat
    cutAt = S (soleReleaseSlot ready)
    0 seedEquation : seedAt = cutAt
    seedEquation = trans (plusZeroRightNeutral (transitionCount pre)) (releaseCompletesPrefix ready)

||| Produce the EXISTING scoped L2R6 move: the two indexed traces, exact
||| full word and occurrences, true foreign-child crossing, both checked
||| declaration-free cuts, actual drop, and replay-owned endpoint.
export
0 admittedOrderedRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, afterFirst, cut, oldBefore, oldMiddle, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst cut} -> {post : Transitions oldMiddle oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (earlier : RetireSpine nameEq keyEq later owner n past) ->
  (crossed : ForeignRetire name key world error value nameEq keyEq later owner cut oldBefore) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) oldBefore = Just (OInsertTag, oldMiddle)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  (kernel : RetirePassageKernel name key world error value nameEq keyEq later owner nextComp m {oldLocalEnd = oldMiddle} crossed after) ->
  AdmittedDistanceMove name key world error value nameEq keyEq (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireSnoc earlier crossed) nextCheck after) (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck earlier (swappedRootCheck (alternatePair kernel))
       (prependRetireSpine (swappedRetire (alternatePair kernel)) (replayedRetireRun (alternateSuffix kernel))))
admittedOrderedRetire {name} {key} {world} {error} {value} {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} {n} {boundary} {afterFirst} {cut} {oldBefore} {oldMiddle} {pre} {past}
  base ready skipNext firstCheck earlier crossed nextCheck after kernel =
  case nativeGroupPassageMeasures base ready skipNext firstCheck earlier crossed nextCheck after kernel of
    (beforeLaw, afterLaw) => admittedFromLiteralPassage nameEq keyEq (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireSnoc earlier crossed) nextCheck after) (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck earlier (swappedRootCheck (alternatePair kernel))
       (prependRetireSpine (swappedRetire (alternatePair kernel)) (replayedRetireRun (alternateSuffix kernel))))
      (groupMoveLiteralPassage {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} {pre} {past} firstCheck crossed nextCheck after kernel)
      (CrossChildRetire {parent = owner} (retiredPayload crossed) (retireFound crossed) (retireParent crossed) (retireForeign crossed))
      (replace {p = ForcedOnTrace nameEq keyEq (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireSnoc earlier crossed) nextCheck after)} (groupCrossingPosition pre firstEdge past (foreignRetireEdge crossed))
        (snd (groupForcedWitnesses (groupForcingFromRelease base ready skipNext firstCheck (RetireSnoc earlier crossed) nextCheck after))))
      (checkedRootCurrentAvailable nameEq keyEq later nextComp oldBefore oldMiddle OInsertTag nextCheck)
      (checkedRootCurrentAvailable nameEq keyEq later nextComp cut (earlyRootState (alternatePair kernel)) OInsertTag
        (swappedRootCheck (alternatePair kernel)))
      n beforeLaw afterLaw (replayedRetireEndpoint (alternateSuffix kernel))
  where
    0 firstEdge : Transition boundary afterFirst
    firstEdge = Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck

||| Count constructors of the old finite iteration, not the current scalar.
export
0 admittedIterationLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldEnd, newEnd : SystemState name key value world error} ->
  {oldTrace : Transitions initial oldEnd} -> {newTrace : Transitions initial newEnd} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
  {newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value newTrace} ->
  DistanceIteration nameEq keyEq oldTrail newTrail -> Nat
admittedIterationLength (IterationDone trail) = 0
admittedIterationLength (IterationMove move rest) = S (admittedIterationLength rest)

||| Exact terminal availability trail of the already existing normalization.
public export
0 normalizedGroupTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n : Nat} ->
  {initial, boundary, afterFirst, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {oldTrace : Transitions initial oldEnd} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  {0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)} ->
  {start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
  (normal : GroupNormalization name key world error value nameEq keyEq seed later owner firstComp nextComp n base firstCheck start) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (groupSecondCheck normal)) (groupSuffix normal))))
normalizedGroupTrail {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} {afterFirst} {base} {firstCheck} normal =
  groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireEmpty afterFirst) (groupSecondCheck normal) (groupSuffixRun normal)

||| Two presentations of the same scoped normalization: the original native
||| phase path and L2R6's finite admitted iteration share literal endpoints.
public export
record GroupDistanceIteration (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (seed, later, owner : name)
  (firstComp, nextComp : Component key value world error) (steps : Nat)
  {initial, boundary, afterFirst, oldEnd : SystemState name key value world error}
  {pre : Transitions initial boundary} {oldTrace : Transitions initial oldEnd}
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre}
  {0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)}
  {start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace}
  (normal : GroupNormalization name key world error value nameEq keyEq seed later owner firstComp nextComp steps base firstCheck start) where
  constructor MkGroupDistanceIteration
  0 measuredIteration : DistanceIteration nameEq keyEq start (normalizedGroupTrail normal)
  0 measuredLength : admittedIterationLength measuredIteration = steps
  0 terminalDistances :
    (rootDistance nameEq keyEq (normalizedGroupTrail normal) (transitionCount pre + 0) = 0,
     rootDistance nameEq keyEq (normalizedGroupTrail normal) (S (transitionCount pre + 0)) = 0,
     totalDistance nameEq keyEq (normalizedGroupTrail normal) = 0)

||| Zero-delay case of the original path. Both terminal coordinates are
||| claimed only after the actual catalog/rank calculation.
export
0 atCutGroupDistanceIteration : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (seed, later, owner : name) ->
  (firstComp, nextComp : Component key value world error) -> {m : Nat} ->
  {initial, boundary, afterFirst, afterSecond, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {post : Transitions afterSecond last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) afterFirst = Just (OInsertTag, afterSecond)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  GroupDistanceIteration name key world error value nameEq keyEq seed later owner firstComp nextComp 0
    (straightenOrderedBirths nameEq keyEq seed later owner firstComp nextComp base ready skipNext firstCheck
      (RetireEmpty afterFirst) nextCheck after)
atCutGroupDistanceIteration nameEq keyEq seed later owner firstComp nextComp {afterFirst} {pre} {post}
  base ready skipNext firstCheck nextCheck after =
  MkGroupDistanceIteration (IterationDone actual) Refl
    (groupDistancesAtCut nameEq keyEq actual (MkRootCatalogEntry firstPosition seed firstComp)
      (MkRootCatalogEntry (S firstPosition) later nextComp) (S (soleReleaseSlot ready)) 0
      (groupForcingFromRelease base ready skipNext firstCheck (RetireEmpty afterFirst) nextCheck after)
      sourceCut (cong S sourceCut))
  where
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
        (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post)))
    actual = groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck
      (RetireEmpty afterFirst) nextCheck after
    0 firstPosition : Nat
    firstPosition = transitionCount pre + 0
    0 sourceCut : firstPosition = S (soleReleaseSlot ready)
    sourceCut = trans (plusZeroRightNeutral (transitionCount pre)) (releaseCompletesPrefix ready)

||| Simultaneously construct the old native GroupNormalization and the old
||| admitted iteration on ITS SAME terminal. This uses R21's native kernel
||| and phase construction; it does not assert equality with an independently
||| evaluated call to the older standalone function.
export
0 constructMeasuredGroup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (seed, later, owner : name) ->
  (firstComp, nextComp : Component key value world error) -> {n, m : Nat} ->
  {initial, boundary, afterFirst, beforeSecond, afterSecond, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst beforeSecond} -> {post : Transitions afterSecond last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (before : RetireSpine nameEq keyEq later owner n past) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) beforeSecond = Just (OInsertTag, afterSecond)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  (normal : GroupNormalization name key world error value nameEq keyEq seed later owner firstComp nextComp n base firstCheck
     (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck before nextCheck after) **
   GroupDistanceIteration name key world error value nameEq keyEq seed later owner firstComp nextComp n normal)
constructMeasuredGroup nameEq keyEq seed later owner firstComp nextComp
  base ready skipNext firstCheck (RetireEmpty state) nextCheck after =
  (straightenOrderedBirths nameEq keyEq seed later owner firstComp nextComp base ready skipNext firstCheck (RetireEmpty state) nextCheck after **
   atCutGroupDistanceIteration nameEq keyEq seed later owner firstComp nextComp base ready skipNext firstCheck nextCheck after)
constructMeasuredGroup nameEq keyEq seed later owner firstComp nextComp
  base ready skipNext firstCheck (RetireSnoc earlier crossed) nextCheck after =
  case constructRetirePassageKernel nameEq keyEq later owner nextComp crossed nextCheck after of
    MkRetirePassageKernel pair replayed =>
      case constructMeasuredGroup nameEq keyEq seed later owner firstComp nextComp base ready skipNext firstCheck earlier
        (swappedRootCheck pair) (prependRetireSpine (swappedRetire pair) (replayedRetireRun replayed)) of
        (MkGroupNormalization rightAfter end newRoot count restTrace rest path ** MkGroupDistanceIteration iteration length terminal) =>
          case groupPassageStep base (releasePrefixOwned ready) firstCheck earlier crossed nextCheck after (MkRetirePassageKernel pair replayed) of
            (physical, external) =>
              (MkGroupNormalization rightAfter end newRoot count restTrace rest
                  (RetirePathAdvance physical external (replayedRetireEndpoint replayed)
                    (groupSchedulePhases base ready skipNext firstCheck (RetireSnoc earlier crossed) nextCheck after) path) **
                MkGroupDistanceIteration
                  (IterationMove (admittedOrderedRetire base ready skipNext firstCheck earlier crossed nextCheck after (MkRetirePassageKernel pair replayed)) iteration)
                  (cong S length) terminal)
