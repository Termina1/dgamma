module DGamma.L2R20RetireProgress

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R6Iteration
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Alternate pair and exact replayed suffix for a specified checked retire
||| immediately before the root. Both entries are derived by the producer.
public export
record RetirePassageKernel (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (root, owner : name)
  (component : Component key value world error) (suffixLength : Nat)
  {source, middle, oldLocalEnd, oldEnd : SystemState name key value world error}
  {oldSuffix : Transitions oldLocalEnd oldEnd}
  (0 crossed : ForeignRetire name key world error value nameEq keyEq root owner source middle)
  (0 suffix : RetireSpine nameEq keyEq root owner suffixLength oldSuffix) where
  constructor MkRetirePassageKernel
  alternatePair : RootRetireSwap name key world error value nameEq keyEq root owner component {oldEnd = oldLocalEnd} crossed
  alternateSuffix : ReplayedRetireSpine name key world error value nameEq keyEq root owner suffixLength
    {current = swappedLocalEnd alternatePair} suffix

||| The positive local move producer. It neither tests a supplied alternate
||| run nor takes a replay oracle; it computes both from the old native pair
||| and the linked source spine of subsequent child Retires.
export
0 constructRetirePassageKernel : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  (component : Component key value world error) -> {n : Nat} ->
  {source, middle, oldLocalEnd, oldEnd : SystemState name key value world error} ->
  {oldSuffix : Transitions oldLocalEnd oldEnd} ->
  (crossed : ForeignRetire name key world error value nameEq keyEq root owner source middle) ->
  (0 oldRoot : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) middle = Just (OInsertTag, oldLocalEnd)) ->
  (suffix : RetireSpine nameEq keyEq root owner n oldSuffix) ->
  RetirePassageKernel name key world error value nameEq keyEq root owner component n {oldLocalEnd} crossed suffix
constructRetirePassageKernel nameEq keyEq root owner component crossed oldRoot suffix =
  extend (swapForeignRetire nameEq keyEq root owner component crossed oldRoot)
  where
    0 extend : (pair : RootRetireSwap name key world error value nameEq keyEq root owner component {oldEnd = oldLocalEnd} crossed) ->
      RetirePassageKernel name key world error value nameEq keyEq root owner component n {oldLocalEnd} crossed suffix
    extend pair = MkRetirePassageKernel pair (replayRetireSpine nameEq keyEq (swappedLocalEnd pair) suffix
      (swappedLocalEndpoint pair)
      (checkedActionTargetValid nameEq keyEq (ORetire (retiredChild (swappedRetire pair))) (earlyRootState pair)
        (swappedLocalEnd pair) ORetireTag (retireChecked (swappedRetire pair))))

||| Both exact indexed splits, with no supplied new split or tail frame.
||| The only word equation used is the one produced by suffix replay.
public export
0 retireKernelNativePassage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {n : Nat} ->
  {initial, source, middle, oldLocalEnd, oldEnd : SystemState name key value world error} ->
  {oldSuffix : Transitions oldLocalEnd oldEnd} ->
  {crossed : ForeignRetire name key world error value nameEq keyEq root owner source middle} ->
  {suffix : RetireSpine nameEq keyEq root owner n oldSuffix} ->
  (pre : Transitions initial source) ->
  (0 oldRoot : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) middle = Just (OInsertTag, oldLocalEnd)) ->
  (kernel : RetirePassageKernel name key world error value nameEq keyEq root owner component n {oldLocalEnd} crossed suffix) ->
  NativeRootPassage name key world error value
    (appendTransitions pre (MoreTransitions (foreignRetireEdge crossed)
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag oldRoot) oldSuffix)))
    (appendTransitions pre
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag (swappedRootCheck (alternatePair kernel)))
        (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel)))))
retireKernelNativePassage {nameEq} {keyEq} {root} {component} {source} {middle} {oldLocalEnd} {oldSuffix} {crossed} {suffix}
  pre oldRoot (MkRetirePassageKernel pair replayed) =
  MkNativeRootPassage root component (ORetire (retiredChild crossed)) source middle oldLocalEnd
    (earlyRootState pair) (swappedLocalEnd pair) pre (foreignRetireEdge crossed)
    (Fired nameEq keyEq (OInsert root Root component) OInsertTag oldRoot)
    (Fired nameEq keyEq (OInsert root Root component) OInsertTag (swappedRootCheck pair))
    (foreignRetireEdge (swappedRetire pair)) oldSuffix (replayedRetireTrace replayed)
    (retireSpineTrail suffix) (retireSpineTrail (replayedRetireRun replayed)) Refl
    (cong ORetire (swappedChildExact pair)) Refl Refl Refl Refl (replayedRetireWord replayed)

||| The generated passage matches the actual external Root input, skips the
||| independently classified child on both sides, and preserves the earlier
||| literal owner-only prefix and the external-empty retirement suffix.
export
0 retireKernelExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {n : Nat} ->
  {initial, source, middle, oldLocalEnd, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial source} -> {oldSuffix : Transitions oldLocalEnd oldEnd} ->
  {crossed : ForeignRetire name key world error value nameEq keyEq root owner source middle} ->
  {suffix : RetireSpine nameEq keyEq root owner n oldSuffix} ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 prefixInternal : All (\event => fst event = Just owner) (phaseEvents nameEq prefixTrail)) ->
  (0 oldRoot : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) middle = Just (OInsertTag, oldLocalEnd)) ->
  (kernel : RetirePassageKernel name key world error value nameEq keyEq root owner component n {oldLocalEnd} crossed suffix) ->
  SameExternalOrchestration nameEq
    (appendTransitions pre (MoreTransitions (foreignRetireEdge crossed)
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag oldRoot) oldSuffix)))
    (appendTransitions pre
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag (swappedRootCheck (alternatePair kernel)))
        (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel)))))
retireKernelExternal {nameEq} {keyEq} {root} {owner} {pre} {crossed} {suffix}
  prefixTrail prefixInternal oldRoot (MkRetirePassageKernel pair replayed) =
  nativePassageExternal nameEq owner (retireKernelNativePassage pre oldRoot (MkRetirePassageKernel pair replayed))
    prefixTrail prefixInternal (retirementOwned crossed) (retirementOwned (swappedRetire pair))
    (ownedSuffixesExternal nameEq owner (retireSpineTrail suffix) (retireSpineTrail (replayedRetireRun replayed))
      (retireSpineOwned suffix) (retireSpineOwned (replayedRetireRun replayed)))
  where
    0 retirementOwned : {start, end : SystemState name key value world error} ->
      (edge : ForeignRetire name key world error value nameEq keyEq root owner start end) ->
      phaseActionOwner nameEq start (transitionAction (foreignRetireEdge edge)) = Just owner
    retirementOwned edge = rewrite retireFound edge in cong phaseParentOwner (retireParent edge)

||| Every positive inspected retirement run has a next native adjacent
||| Root move. Only the reachable release-prefix internal classification and
||| existing checked old trace capital are inputs. Full phase acceptance is
||| a further seam, not a legality or endpoint hypothesis here.
export
0 positiveRetireSpineMove : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  (component : Component key value world error) -> {n, tailLength : Nat} ->
  {initial, boundary, oldSource, oldLocalEnd, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions boundary oldSource} -> {suffixTrace : Transitions oldLocalEnd oldEnd} ->
  (releasePrefix : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 prefixInternal : All (\event => fst event = Just owner) (phaseEvents nameEq releasePrefix)) ->
  (positive : RetireSpine nameEq keyEq root owner (S n) past) ->
  (0 oldRoot : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) oldSource = Just (OInsertTag, oldLocalEnd)) ->
  (suffix : RetireSpine nameEq keyEq root owner tailLength suffixTrace) ->
  (newEnd : SystemState name key value world error **
    (newTrace : Transitions initial newEnd **
      (NativeRootPassage name key world error value
        (appendTransitions pre (appendTransitions past
          (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag oldRoot) suffixTrace))) newTrace,
       SameExternalOrchestration nameEq
        (appendTransitions pre (appendTransitions past
          (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag oldRoot) suffixTrace))) newTrace,
       RegistryExtensional name key world error value nameEq oldEnd newEnd)))
positiveRetireSpineMove nameEq keyEq root owner component {pre} {suffixTrace}
  releasePrefix prefixInternal (RetireSnoc {pre = earlierTrace} earlier crossed) oldRoot suffix =
  certify (constructRetirePassageKernel nameEq keyEq root owner component crossed oldRoot suffix)
  where
    0 oldRemaining : Transitions oldSource oldEnd
    oldRemaining = MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag oldRoot) suffixTrace
    0 reassociateOld :
      appendTransitions (appendTransitions pre earlierTrace) (MoreTransitions (foreignRetireEdge crossed) oldRemaining) =
      appendTransitions pre (appendTransitions (appendTransitions earlierTrace (MoreTransitions (foreignRetireEdge crossed) NoTransitions)) oldRemaining)
    reassociateOld = trans (appendTransitionsAssociative pre earlierTrace (MoreTransitions (foreignRetireEdge crossed) oldRemaining))
      (cong (appendTransitions pre) (sym (appendTransitionsAssociative earlierTrace (MoreTransitions (foreignRetireEdge crossed) NoTransitions) oldRemaining)))
    0 producedTrace : (kernel : RetirePassageKernel name key world error value nameEq keyEq root owner component tailLength {oldLocalEnd} crossed suffix) ->
      Transitions initial (replayedRetireEnd (alternateSuffix kernel))
    producedTrace kernel = appendTransitions (appendTransitions pre earlierTrace)
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag (swappedRootCheck (alternatePair kernel)))
        (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel))))
    0 certify : (kernel : RetirePassageKernel name key world error value nameEq keyEq root owner component tailLength {oldLocalEnd} crossed suffix) ->
      (newEnd : SystemState name key value world error **
        (newTrace : Transitions initial newEnd **
          (NativeRootPassage name key world error value
            (appendTransitions pre (appendTransitions (appendTransitions earlierTrace (MoreTransitions (foreignRetireEdge crossed) NoTransitions)) oldRemaining)) newTrace,
           SameExternalOrchestration nameEq
            (appendTransitions pre (appendTransitions (appendTransitions earlierTrace (MoreTransitions (foreignRetireEdge crossed) NoTransitions)) oldRemaining)) newTrace,
           RegistryExtensional name key world error value nameEq oldEnd newEnd)))
    certify kernel = (replayedRetireEnd (alternateSuffix kernel) ** (producedTrace kernel **
      (replace {p = \word => NativeRootPassage name key world error value word (producedTrace kernel)} reassociateOld
        (retireKernelNativePassage (appendTransitions pre earlierTrace) oldRoot kernel),
       replace {p = \word => SameExternalOrchestration nameEq word (producedTrace kernel)} reassociateOld
        (retireKernelExternal (appendAvailability releasePrefix (retireSpineTrail earlier))
          (ownedTrailsAppend nameEq owner releasePrefix (retireSpineTrail earlier) prefixInternal (retireSpineOwned earlier)) oldRoot kernel),
       replayedRetireEndpoint (alternateSuffix kernel))))
