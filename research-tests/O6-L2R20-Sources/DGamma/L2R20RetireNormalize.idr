module DGamma.L2R20RetireNormalize

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5CurrentCut
import DGamma.L2R5RootCatalog
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireProgress
import DGamma.L2R20RetireScans
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| All structural phases of one actual checked trail. No scan-acceptance
||| predicate is substituted for the native interval inhabitants.
public export
RetireSchedulePhaseFamily : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  DecEq name -> DecEq key -> DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace -> Type
RetireSchedulePhaseFamily {name} {key} {world} {error} {value} nameEq keyEq trail =
  (item : RootCatalogEntry name key world error value) ->
  (0 member : Elem item (scanRootCatalog 0 trail)) ->
  (0 forced : ForcedOnTrace nameEq keyEq trail (catalogOrdinal item)) ->
  ForcedRootPhase name key world error value nameEq keyEq trail item

||| A finite path of actual adjacent native moves. Every vertex owns its
||| full phase family; the next vertex is literally the next step's source.
||| Length is structural, not an accessibility or distance-zero assertion.
public export
data RetirePhasePath : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> Nat ->
  {initial, firstEnd, lastEnd : SystemState name key value world error} ->
  {first : Transitions initial firstEnd} -> {last : Transitions initial lastEnd} ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value first ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value last -> Type where
  RetirePathAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
    (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
    (0 phases : RetireSchedulePhaseFamily nameEq keyEq trail) -> RetirePhasePath nameEq keyEq 0 trail trail
  RetirePathAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {n : Nat} ->
    {initial, oldEnd, middleEnd, finalState : SystemState name key value world error} ->
    {oldTrace : Transitions initial oldEnd} -> {middleTrace : Transitions initial middleEnd} -> {endTrace : Transitions initial finalState} ->
    {oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
    {middleTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value middleTrace} ->
    {endTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value endTrace} ->
    (0 passage : NativeRootPassage name key world error value oldTrace middleTrace) ->
    (0 external : SameExternalOrchestration nameEq oldTrace middleTrace) ->
    (0 endpoint : RegistryExtensional name key world error value nameEq oldEnd middleEnd) ->
    (0 phases : RetireSchedulePhaseFamily nameEq keyEq oldTrail) ->
    (later : RetirePhasePath nameEq keyEq n middleTrail endTrail) -> RetirePhasePath nameEq keyEq (S n) oldTrail endTrail

||| Restricted terminal result: the same release prefix is immediately
||| followed by the actual checked root, then the native retire suffix.
||| No scalar distance, `PlacedBundle` or global NF is used as a synonym.
public export
record RetireNormalization (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (root, owner : name)
  (component : Component key value world error) (steps : Nat)
  {initial, boundary, oldEnd : SystemState name key value world error}
  {pre : Transitions initial boundary} {oldTrace : Transitions initial oldEnd}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre)
  (start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace) where
  constructor MkRetireNormalization
  terminalRootAfter : SystemState name key value world error
  terminalEnd : SystemState name key value world error
  0 terminalRootCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) boundary = Just (OInsertTag, terminalRootAfter)
  terminalRetireCount : Nat
  terminalRetireTrace : Transitions terminalRootAfter terminalEnd
  terminalRetireRun : RetireSpine nameEq keyEq root owner terminalRetireCount terminalRetireTrace
  0 terminalNativePath : RetirePhasePath nameEq keyEq steps start
    (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base (RetireEmpty boundary) terminalRootCheck terminalRetireRun)

||| Reassociate the two EXACT native spines seen by structural recursion.
||| The continuation extends the very state produced by alternate replay.
export
0 retireReassociateStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, cut, oldBefore, oldMiddle, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions boundary cut} -> {oldSuffix : Transitions oldMiddle oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 baseInternal : All (\event => fst event = Just owner) (phaseEvents nameEq base)) ->
  (earlier : RetireSpine nameEq keyEq root owner n past) ->
  (crossed : ForeignRetire name key world error value nameEq keyEq root owner cut oldBefore) ->
  (0 oldRoot : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) oldBefore = Just (OInsertTag, oldMiddle)) ->
  (suffix : RetireSpine nameEq keyEq root owner m oldSuffix) ->
  (kernel : RetirePassageKernel name key world error value nameEq keyEq root owner component m {oldLocalEnd = oldMiddle} crossed suffix) ->
  (NativeRootPassage name key world error value
    (appendTransitions pre (appendTransitions (appendTransitions past (MoreTransitions (foreignRetireEdge crossed) NoTransitions))
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag oldRoot) oldSuffix)))
    (appendTransitions pre (appendTransitions past
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag (swappedRootCheck (alternatePair kernel)))
        (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel)))))),
   SameExternalOrchestration nameEq
    (appendTransitions pre (appendTransitions (appendTransitions past (MoreTransitions (foreignRetireEdge crossed) NoTransitions))
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag oldRoot) oldSuffix)))
    (appendTransitions pre (appendTransitions past
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag (swappedRootCheck (alternatePair kernel)))
        (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel)))))))
retireReassociateStep {nameEq} {keyEq} {root} {owner} {component} {pre} {past} {oldSuffix}
  base baseInternal earlier crossed oldRoot suffix kernel =
  rewrite appendTransitionsAssociative past (MoreTransitions (foreignRetireEdge crossed) NoTransitions) oldTail in
  rewrite sym (appendTransitionsAssociative pre past (MoreTransitions (foreignRetireEdge crossed) oldTail)) in
  rewrite sym (appendTransitionsAssociative pre past newTail) in
  (retireKernelNativePassage (appendTransitions pre past) oldRoot kernel,
   retireKernelExternal (appendAvailability base (retireSpineTrail earlier))
    (ownedTrailsAppend nameEq owner base (retireSpineTrail earlier) baseInternal (retireSpineOwned earlier)) oldRoot kernel)
  where
    0 oldTail : Transitions oldBefore oldEnd
    oldTail = MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag oldRoot) oldSuffix
    0 newTail : Transitions cut (replayedRetireEnd (alternateSuffix kernel))
    newTail = MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag (swappedRootCheck (alternatePair kernel)))
      (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel)))

||| Structural normalizer on the explicit one-root retirement domain.
||| Every positive constructor moves the actual last preceding Retire past
||| the root, checks/replays the continuation, and recurses on its STRICT
||| source-spine subterm. The Z case keeps the reached root at the real cut.
export
0 straightenReleaseRetireRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  (component : Component key value world error) -> {n, m : Nat} ->
  {initial, boundary, oldBefore, oldMiddle, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions boundary oldBefore} -> {oldSuffix : Transitions oldMiddle oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner component base) ->
  (before : RetireSpine nameEq keyEq root owner n past) ->
  (0 oldRoot : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) oldBefore = Just (OInsertTag, oldMiddle)) ->
  (suffix : RetireSpine nameEq keyEq root owner m oldSuffix) ->
  RetireNormalization name key world error value nameEq keyEq root owner component n base
    (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base before oldRoot suffix)
straightenReleaseRetireRun nameEq keyEq root owner component {m} {oldMiddle} {oldEnd} {oldSuffix}
  base ready (RetireEmpty state) oldRoot suffix =
  MkRetireNormalization oldMiddle oldEnd oldRoot m oldSuffix suffix
    (RetirePathAtCut (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base (RetireEmpty state) oldRoot suffix)
      (retireSchedulePhases base ready (RetireEmpty state) oldRoot suffix))
straightenReleaseRetireRun nameEq keyEq root owner component base ready (RetireSnoc earlier crossed) oldRoot suffix =
  case constructRetirePassageKernel nameEq keyEq root owner component crossed oldRoot suffix of
    MkRetirePassageKernel pair replayed =>
      case straightenReleaseRetireRun nameEq keyEq root owner component base ready earlier (swappedRootCheck pair)
        (prependRetireSpine (swappedRetire pair) (replayedRetireRun replayed)) of
        MkRetireNormalization rootAfter end newRoot count restTrace rest later =>
          case retireReassociateStep base (releasePrefixOwned ready) earlier crossed oldRoot suffix (MkRetirePassageKernel pair replayed) of
            (physical, external) => MkRetireNormalization rootAfter end newRoot count restTrace rest
              (RetirePathAdvance physical external (replayedRetireEndpoint replayed)
                (retireSchedulePhases base ready (RetireSnoc earlier crossed) oldRoot suffix) later)

||| Compose the actual extensional endpoint across every produced edge and
||| retain the terminal full phase family from the actual last trail.
export
0 retirePathTerminalFacts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {n : Nat} ->
  {initial, firstEnd, lastEnd : SystemState name key value world error} ->
  {first : Transitions initial firstEnd} -> {last : Transitions initial lastEnd} ->
  {start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value first} ->
  {end : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value last} ->
  RetirePhasePath nameEq keyEq n start end ->
  (RegistryExtensional name key world error value nameEq firstEnd lastEnd, RetireSchedulePhaseFamily nameEq keyEq end)
retirePathTerminalFacts (RetirePathAtCut trail phases) = (MkRegistryExtensional Refl (\wanted => Refl), phases)
retirePathTerminalFacts (RetirePathAdvance physical external endpoint phases later) =
  case retirePathTerminalFacts later of
    (restEndpoint, finalPhases) => (extensionalTransitive endpoint restEndpoint, finalPhases)

||| Restricted terminal placement, stronger than a zero in a saturating
||| distance: locate the real root birth at the physical release-ending
||| cut and retain its checked source declaration availability.
public export
record RetireCutPlacement (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (root : name) (component : Component key value world error)
  {initial, finalState : SystemState name key value world error} {trace : Transitions initial finalState}
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) (physicalCut : Nat) where
  constructor MkRetireCutPlacement
  cutBirth : LocatedActionOccurrence (OInsert root Root component) trace
  0 cutBirthOrdinal : locatedActionOrdinal cutBirth = physicalCut
  0 cutBirthAnchor : anchorOf nameEq keyEq trail (locatedActionOrdinal cutBirth) = Just physicalCut
  0 cutBirthFree : DGamma.CP5AvailabilityAwarePlacement.rootDeclaredProvisionsFree name key world error value keyEq
    component (actionBeforeState cutBirth) = True

||| Derive location, exact release anchor and declaration check on the
||| actual produced terminal trace. Nothing is reconstructed from a Nat 0.
export
0 retireNormalizationPlacement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {n : Nat} ->
  {initial, boundary, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {oldTrace : Transitions initial oldEnd} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  {start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace} ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner component base) ->
  (normal : RetireNormalization name key world error value nameEq keyEq root owner component n base start) ->
  RetireCutPlacement name key world error value nameEq keyEq root component
    (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base (RetireEmpty boundary)
      (terminalRootCheck normal) (terminalRetireRun normal)) (transitionCount pre)
retireNormalizationPlacement {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {owner} {component}
  {initial} {boundary} {pre} {base} ready normal =
  case retireScheduleScans base ready (RetireEmpty boundary) (terminalRootCheck normal) (terminalRetireRun normal) of
    (catalog, releases, ordered) => MkRetireCutPlacement birth Refl
      (trans (cong (anchorOf nameEq keyEq atTerminal) (sym (plusZeroRightNeutral (transitionCount pre))))
        (trans (fst (singletonReleaseAnchor nameEq keyEq root component atTerminal (transitionCount pre + 0)
          (soleReleaseSlot ready) catalog releases)) (cong Just (sym (releaseCompletesPrefix ready)))))
      (checkedRootCurrentAvailable nameEq keyEq root component boundary (terminalRootAfter normal) OInsertTag (terminalRootCheck normal))
  where
    0 edge : Transition boundary (terminalRootAfter normal)
    edge = Fired nameEq keyEq (OInsert root Root component) OInsertTag (terminalRootCheck normal)
    0 atTerminal : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions pre (MoreTransitions edge (terminalRetireTrace normal)))
    atTerminal = retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base (RetireEmpty boundary)
      (terminalRootCheck normal) (terminalRetireRun normal)
    0 birth : LocatedActionOccurrence (OInsert root Root component)
      (appendTransitions pre (MoreTransitions edge (terminalRetireTrace normal)))
    birth = MkLocatedActionOccurrence boundary (terminalRootAfter normal) pre edge (terminalRetireTrace normal) Refl Refl
