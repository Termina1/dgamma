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
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19AttachedTransportSpike
import DGamma.CP5O19WholeBlockSpike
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
