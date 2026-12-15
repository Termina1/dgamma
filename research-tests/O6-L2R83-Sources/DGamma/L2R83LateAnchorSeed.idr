module DGamma.L2R83LateAnchorSeed

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R7ObservedAny
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R18NativePassage
import DGamma.L2R31CausalAnchor
import DGamma.L2R74QuietExtension
import DGamma.L2R83LateQueryAnchor
import DGamma.L2R83PairedQuerySeed

%default total
%unbound_implicits off

||| At an observed Just on any actual late row, recover the scanner's
||| seed from early acceptance and derive the independent late ordinal cap.
export
0 lateAnchorSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (oldQuiet : QuietExtension ne ke (passagePrefix passage) old) ->
  (newQuiet : QuietExtension ne ke (passagePrefix passage) new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (late : RootCatalogEntry name key world error value) -> (0 member : Elem late (scanRootCatalog 0 left)) ->
  (anchor : Nat) -> (0 atLateAnchor : anchorOf ne ke left (catalogOrdinal late) = Just anchor) ->
  (0 checked : phaseScanOk ne ke right = True) ->
  ((anchor <= catalogOrdinal late) = True,
   AnyHit (phaseAnchorSeedCheck ne ke left late anchor) (scanRootCatalog 0 left))
lateAnchorSeed {ne} {ke} passage oldQuiet newQuiet base left right skip late member anchor atLateAnchor checked =
  case lateQueryAnchor passage oldQuiet newQuiet base left right skip late member of
    (rank ** (early ** (atEarly, atLate, sameAnchor))) =>
      (lteToLeTrue (anchorDoesNotSeeFuture ne ke left (catalogOrdinal late) anchor atLateAnchor),
       pairedQuerySeed passage oldQuiet newQuiet base left right skip rank anchor early late atEarly atLate
         (trans sameAnchor atLateAnchor) checked)
