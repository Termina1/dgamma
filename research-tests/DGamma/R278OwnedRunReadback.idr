module DGamma.R278OwnedRunReadback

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
import DGamma.CP5O19WholeBlockSpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278NativeReached
import DGamma.R278OwnedOperation

%default total
%unbound_implicits off

||| Read back the operation's entire tape at the dependent endpoint and its
||| exact finite script. The equation joins it to the original R277 run,
||| not to a nominal legacy operation or to another tape with the same word.
public export
0 r278OwnedRunReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  {selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique} ->
  (target : R278NativeReached name key world error value nameEq keyEq protocol swap source blocks bundle safety unique selected) ->
  (the (end : SystemState name key value world error ** tape : Transitions first end **
    FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source tape)
    (blockSwapFinal (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target) **
     blockSwapTrace (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target) **
     wholeBlockFiniteDerivation (blockSwapWholeDerivation (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)))) =
  (cursorFinal (columnCursor (expandedColumns (selectedColumns selected))) **
   cursorTrace (columnCursor (expandedColumns (selectedColumns selected))) **
   cursorDerivation (columnCursor (expandedColumns (selectedColumns selected))))
r278OwnedRunReadback nameEq keyEq protocol swap source blocks bundle safety unique target =
  trans (cong (\chain => (cursorFinal (columnCursor (expandedRun (nativeWhole target))) **
      cursorTrace (columnCursor (expandedRun (nativeWhole target))) ** chain))
    (certifiedWholeChainExact (o19ActualWholeBlockObligation (nativeWhole target))))
    (cong (\run => (cursorFinal (columnCursor run) ** cursorTrace (columnCursor run) ** cursorDerivation (columnCursor run))) (nativeRunExact target))
