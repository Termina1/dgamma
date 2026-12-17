module DGamma.R278ReachSelectedColumns

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19ArbitraryAttachedOrderSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19UntouchedAttachedSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278SelectedSchedule
import DGamma.R278MeasuredSelectionPair
import DGamma.R278MoveSelectedPair
import DGamma.R278NativeReached

%default total
%unbound_implicits off

||| Use the public native-grammar tail only. Even untouched prefix/suffix
||| actors are reached on the exact selected columns, with no second replay.
public export
0 r278ReachSelectedColumns :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
  R278NativeReached name key world error value nameEq keyEq protocol swap source blocks bundle safety unique selected
r278ReachSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique selected =
  case o19ObservedColumnsWholeAndRun nameEq keyEq protocol swap source blocks bundle safety unique (selectedColumns selected) of
    (whole ** sameRun) => case r278MoveSelectedPair nameEq keyEq protocol swap source blocks bundle safety unique selected (expandedRun whole) (sym sameRun) of
      (pair ** (rightExact, leftExact)) =>
        MkR278NativeReached {nameEq} {keyEq} {protocol} {swap} {source} {blocks} {bundle} {safety} {unique} {selected}
          whole sameRun pair rightExact leftExact
          (o19ReachedFromOneSidedNativeGrammar nameEq keyEq protocol swap source blocks bundle safety unique whole
            (r278SelectedSchedule nameEq keyEq protocol swap source blocks bundle safety unique selected whole sameRun) pair)
          Refl
