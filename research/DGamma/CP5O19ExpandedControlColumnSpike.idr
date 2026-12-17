module DGamma.CP5O19ExpandedControlColumnSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19AttachedTransportSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ReachedBlocksSpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| One column, not a whole selected block (which always has an opening).
||| Its actual cut, right word, residual word and width × 1 count all come
||| from the produced control row. No second endpoint or smaller-run oracle.
export
0 o19ControlSingleColumn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> (earlier : Transitions initial before) ->
  (spine : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) -> {controlled : name} -> {fiber : Fiber name key value world error} ->
  O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber ->
  O19ColumnRun name key world error value protocol nameEq keyEq source earlier
    (o19ActionWord spine) [transitionAction right] (o19ActionWord later)
o19ControlSingleColumn earlier spine right later row =
  MkO19ColumnRun (mixedRowCursor (wordRow (controlWord row))) (mixedRowMiddle (wordRow (controlWord row)))
    (MoreTransitions (mixedRowRight (wordRow (controlWord row))) NoTransitions) (mixedRowRest (wordRow (controlWord row)))
    (mixedRowDecomposition (wordRow (controlWord row)))
    (cong (\action => [action]) (mixedRowAction (wordRow (controlWord row)))) (wordRowRest (controlWord row))
    (trans (mixedRowNodeCount (wordRow (controlWord row)))
      (trans (sym (o19ActionWordLength spine)) (sym (multOneRightNeutral (length (o19ActionWord spine))))))

||| Certify every node's TRUE original occurrence coordinates. The fixed
||| right coordinate is after the ORIGINAL left spine, not the reached cut;
||| the left coordinates descend in the original order.
export
0 o19ControlRowOriginPositions :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {earlier : Transitions initial before} ->
  {spine : Transitions before rightBefore} -> {right : Transition rightBefore rightAfter} ->
  {later : Transitions rightAfter sourceFinal} -> {controlled : name} -> {fiber : Fiber name key value world error} ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber) ->
  globalCrossingPositions (o19BuildGlobalOriginPlan (identityActionRegistrationReplayCorrespondence source) (o19IdentityOrdinalMap source)
    (cursorDerivation (mixedRowCursor (wordRow (controlWord row))))) =
  o19FixedRowPairs (transitionCount earlier) (transitionCount earlier + transitionCount spine) (transitionCount spine)
o19ControlRowOriginPositions {source} {earlier} {spine} row =
  trans (o19GlobalPlanSites (identityActionRegistrationReplayCorrespondence source) (o19IdentityOrdinalMap source)
    (cursorDerivation (mixedRowCursor (wordRow (controlWord row)))))
    (trans (cong (o19OriginsAtSites (ordinalOrigin (o19IdentityOrdinalMap source))) (controlRowSites row))
      (o19RowOriginFixed (ordinalOrigin (o19IdentityOrdinalMap source)) (transitionCount earlier) (transitionCount spine)
        (transitionCount earlier) (transitionCount earlier + transitionCount spine)
        (\index, bound => o19IdentityOrdinalMapPoint source (transitionCount earlier + index))
        (o19IdentityOrdinalMapPoint source (transitionCount earlier + transitionCount spine))))

||| Nonempty left spine supplies a nonempty native chain, not a separately
||| chosen sequence of equivalent states. The chain projection is exact.
export
0 o19ControlColumnNonEmpty :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, before, leftMiddle, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {earlier : Transitions initial before} ->
  {head : Transition before leftMiddle} -> {rest : Transitions leftMiddle rightBefore} ->
  {right : Transition rightBefore rightAfter} -> {later : Transitions rightAfter sourceFinal} ->
  {controlled : name} -> {fiber : Fiber name key value world error} ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions head rest) right later controlled fiber) ->
  O19NonEmptyChain name key world error value protocol nameEq keyEq (cursorDerivation (mixedRowCursor (wordRow (controlWord row))))
o19ControlColumnNonEmpty row =
  o19ObserveNonEmptyChain (cursorDerivation (mixedRowCursor (wordRow (controlWord row))))
    (\zero => uninhabited (trans (sym (mixedRowNodeCount (wordRow (controlWord row)))) zero))

||| Relocate the actual owned release when the selected right core here is
||| one native child-Remove. The reached singleton is cut from the same row
||| cursor; the identical release fiber carries its parent and provision.
export
0 o19ControlColumnRelease :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {earlier : Transitions initial before} ->
  {spine : Transitions before rightBefore} -> {right : Transition rightBefore rightAfter} ->
  {later : Transitions rightAfter sourceFinal} -> {actor : name} -> {component : Component key value world error} ->
  (release : AttachedRelease name key world error value nameEq actor (MoreTransitions right NoTransitions) component) ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later (releasedChild release) (releasedFiber release)) ->
  transitionAction right = ORemove (releasedChild release) ->
  AttachedRelease name key world error value nameEq actor
    (MoreTransitions (mixedRowRight (wordRow (controlWord row))) NoTransitions) component
o19ControlColumnRelease {before} release row removed =
  o19AttachedReleaseAtReplay release
    (MkLocatedActionOccurrence before (mixedRowMiddle (wordRow (controlWord row))) NoTransitions
      (mixedRowRight (wordRow (controlWord row))) NoTransitions
      (trans (mixedRowAction (wordRow (controlWord row))) removed) Refl)
    (controlAtCut row)

||| Reconstruct installedness over the real reached singleton. It comes from
||| the reached bundle's own alignment and the physical row decomposition,
||| not from an independent target state or a proposed control certificate.
export
0 o19ControlColumnInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> (earlier : Transitions initial before) ->
  {spine : Transitions before rightBefore} -> {right : Transition rightBefore rightAfter} ->
  {later : Transitions rightAfter sourceFinal} -> {controlled : name} -> {fiber : Fiber name key value world error} ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber) ->
  {action : Action name key value world error} -> O19LocalControl controlled action -> transitionAction right = action ->
  (actor : name) -> installedAt @{nameEq} actor before = True ->
  InstalledTrace name key world error value nameEq keyEq actor (MoreTransitions (mixedRowRight (wordRow (controlWord row))) NoTransitions)
o19ControlColumnInstalled {name} {key} {world} {error} {value} nameEq keyEq protocol earlier row control labelled actor atStart =
  o19InstalledNoUnloadTrace nameEq keyEq actor (MoreTransitions (mixedRowRight (wordRow (controlWord row))) NoTransitions)
    (fst (alignedAppendSplit (MoreTransitions (mixedRowRight (wordRow (controlWord row))) NoTransitions) (mixedRowRest (wordRow (controlWord row)))
      (snd (alignedAppendSplit earlier (MoreTransitions (mixedRowRight (wordRow (controlWord row))) (mixedRowRest (wordRow (controlWord row))))
        (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym (mixedRowDecomposition (wordRow (controlWord row)))) (replayAligned (cursorBundle (mixedRowCursor (wordRow (controlWord row))))))))))
    (NoParentUnloadStep (mixedRowRight (wordRow (controlWord row))) NoTransitions
      (\closing => notUnload control (trans (sym (trans (mixedRowAction (wordRow (controlWord row))) labelled)) closing))
      NoParentUnloadEnd) atStart
  where
    0 notUnload : {action : Action name key value world error} -> O19LocalControl controlled action -> action = LUnload actor -> Void
    notUnload LocalRetire nope = case nope of Refl impossible
    notUnload LocalRemove nope = case nope of Refl impossible

||| Rebuild the actual reached child-control grammar at its physical cut.
||| The exact parent and full source fiber are threaded from the original
||| right edge through the row, not inferred from the residual action word.
export
0 o19ControlColumnChildCore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {earlier : Transitions initial before} ->
  {spine : Transitions before rightBefore} -> {right : Transition rightBefore rightAfter} ->
  {later : Transitions rightAfter sourceFinal} -> {controlled, owner : name} -> {fiber : Fiber name key value world error} ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber) ->
  {action : Action name key value world error} -> O19LocalControl controlled action -> transitionAction right = action ->
  fiberParent fiber = ChildOf owner ->
  ActorLifecycleCore nameEq owner (MoreTransitions (mixedRowRight (wordRow (controlWord row))) NoTransitions)
o19ControlColumnChildCore {controlled} {fiber} row LocalRetire action parent =
  CoreChildRetireStep (mixedRowRight (wordRow (controlWord row))) NoTransitions controlled fiber
    (controlAtCut row) parent (trans (mixedRowAction (wordRow (controlWord row))) action) CoreLifecycleEnd
o19ControlColumnChildCore {controlled} {fiber} row LocalRemove action parent =
  CoreChildRemoveStep (mixedRowRight (wordRow (controlWord row))) NoTransitions controlled fiber
    (controlAtCut row) parent (trans (mixedRowAction (wordRow (controlWord row))) action) CoreLifecycleEnd

||| The earlier installed bit belongs to the same aligned foreign spine.
||| No target-state installation fact is supplied to the reconstruction.
export
0 o19InstalledBeforeOwnedActivationSpine :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected, owner : name) -> Not (selected = owner) ->
  {first, last : SystemState name key value world error} ->
  (spine : Transitions first last) -> AlignedTransitions name key world error value nameEq keyEq spine ->
  O19OwnedPaperActivations owner spine -> installedAt @{nameEq} selected last = True -> installedAt @{nameEq} selected first = True
o19InstalledBeforeOwnedActivationSpine nameEq keyEq selected owner foreign _ AlignedEnd classes installed = installed
o19InstalledBeforeOwnedActivationSpine {first} nameEq keyEq selected owner foreign _
  (AlignedStep {middle} action tag checked rest tail) classes installed =
    case classes (Fired nameEq keyEq action tag checked) OccursHere of
      (_, owned) => trans (foreignInstalledStable nameEq keyEq selected action
        (\same => foreign (trans same (trans (sym (o19TransitionActorOwner (Fired nameEq keyEq action tag checked))) owned)))
        first middle tag (checkedActionProjects nameEq keyEq action first middle tag checked))
        (o19InstalledBeforeOwnedActivationSpine nameEq keyEq selected owner foreign rest tail (\step, occurs => classes step (OccursLater occurs)) installed)

||| On the one-sided installed subdomain the initial bit is derived from
||| the real source cut, and the reached singleton uses the row's own cut.
export
0 o19ControlColumnInstalledFromLater :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (spine : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) ->
  appendTransitions earlier (appendTransitions spine (MoreTransitions right later)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (owner, selected : name) -> Not (selected = owner) -> O19OwnedPaperActivations owner spine ->
  installedAt @{nameEq} selected rightBefore = True ->
  {controlled : name} -> {fiber : Fiber name key value world error} ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber) ->
  {action : Action name key value world error} -> O19LocalControl controlled action -> transitionAction right = action ->
  InstalledTrace name key world error value nameEq keyEq selected (MoreTransitions (mixedRowRight (wordRow (controlWord row))) NoTransitions)
o19ControlColumnInstalledFromLater {name} {key} {world} {error} {value} nameEq keyEq protocol source earlier spine right later exact bundle owner selected distinct classes installed row control labelled =
  o19ControlColumnInstalled nameEq keyEq protocol earlier row control labelled selected
    (o19InstalledBeforeOwnedActivationSpine nameEq keyEq selected owner distinct spine
      (fst (alignedAppendSplit spine (MoreTransitions right later)
        (snd (alignedAppendSplit earlier (appendTransitions spine (MoreTransitions right later))
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym exact) (replayAligned bundle))))))
      classes installed)
