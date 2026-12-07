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
