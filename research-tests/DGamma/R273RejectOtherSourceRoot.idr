module DGamma.R273RejectOtherSourceRoot

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19WholeRootObstructionSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R267MappedCell
import DGamma.R273MeasureSourceBlockAction

%default total
%unbound_implicits off

||| If the pending root and original image birth are in opposite
||| selected source ranges, Whole would cross their exact original pair.
||| The cursor's actual uniqueness and external order prohibit that.
public export
0 r273RejectOtherSourceRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, targetEnd, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, attached : name} -> {component, attachedComponent : Component key value world error} -> {origin, sourceAt : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt) ->
  {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace (rootCursor packet)) target} ->
  {segment : Transitions start end} -> {segmentAt : Nat} ->
  {local : LocatedActionOccurrence (OInsert attached Root attachedComponent) segment} -> (cell : R267MappedCell chain segmentAt local) ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder (cursorTrace (rootCursor packet))} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap (cursorTrace (rootCursor packet))
    blocks (cursorBundle (rootCursor packet))} ->
  (leftPos, rightPos : Nat) ->
  LT leftPos (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  LT rightPos (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + leftPos = sourceAt ->
  transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + rightPos =
    segmentAt + locatedActionOrdinal local ->
  {hypotheticalEnd : SystemState name key value world error} -> {hypothetical : Transitions initial hypotheticalEnd} ->
  Not (WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap (cursorTrace (rootCursor packet))
    blocks (cursorBundle (rootCursor packet)) safety hypothetical)
r273RejectOtherSourceRoot packet {chain} cell {swap} {blocks} {safety} leftPos rightPos leftBound rightBound leftAt rightAt whole =
  o19WholeNoTwoSelectedRootBirths whole (cursorUnique (rootCursor packet)) leftPos rightPos leftBound rightBound
    (r273MeasureSourceBlockAction (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) leftPos leftBound
      (actualOccurrence (rootSite packet)) (trans leftAt (sym (actualOrdinal (rootSite packet)))))
    (r273MeasureSourceBlockAction (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) rightPos rightBound
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (mappedHit cell)) (trans rightAt (sym (mappedOrigin cell))))
