module DGamma.R275OperationalRightImageGapDemand

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R274OperationalRightImageDemand
import DGamma.R275OperationalRightGapCriterion
import DGamma.R275OperationalTargetOrder

%default total
%unbound_implicits off

||| Re-express B15's actual same-map non-lifecycle decision without
||| changing the image coordinate: a slot survives exactly the gap charge.
public export
0 r275OperationalRightImageGapDemand : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (member : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
  {segment : Transitions start end} -> {segmentAt : Nat} -> {root : name} -> {component : Component key value world error} ->
  {local : LocatedActionOccurrence (OInsert root Root component) segment} ->
  (cell : R267MappedCell (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step))) segmentAt local) ->
  (slot : Nat) -> LT slot (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  segmentAt + locatedActionOrdinal local = transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + slot ->
  (transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks step) (actorRight swap) member)) + slot = locatedActionOrdinal (mappedHit cell),
   Dec (LT (slot + transitionCount (betweenBlocks (r275OperationalTargetOrder step member leftIn)))
     (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))))
r275OperationalRightImageGapDemand step member leftIn cell slot bound original =
  case r274OperationalRightImageDemand step member cell slot bound original of
    (coordinate, decision) =>
      case r275OperationalRightGapCriterion step member leftIn slot of
        (charge, recover) => case decision of
          Yes inside => (coordinate, Yes (charge inside))
          No outside => (coordinate, No (outside . recover))
