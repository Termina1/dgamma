module DGamma.R280SelectOwnedReadbacks

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278NativeReached
import DGamma.R279BodyOrchestrationAt

import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.R275BlockImageRetention
import DGamma.R278MeasuredSelectionPair
import DGamma.R278TargetSite
import DGamma.R278OwnedOperation
import DGamma.R278OwnedBlockReadbacks
import DGamma.R278RetainedOperation
import DGamma.R278OwnedRunReadback
import DGamma.R279OwnedBlockFromSameSite
import DGamma.R280SelectOriginalColumns

%default total
%unbound_implicits off

||| One original selection feeds this operation-indexed continuation.
||| Use B16's literal memberships; transport B17's retention at the block
||| type, not at Elem. B18 identifies the same operation's finite run.
public export
0 r280SelectOwnedReadbacks :
  {name, key, world, error, result : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (accept :
    (selected : R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique) ->
    (target : R278NativeReached name key world error value nameEq keyEq protocol swap source blocks bundle safety unique selected) ->
    (rightIn : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
    r278TargetSite swap rightIn = O19SiteRight -> r278TargetSite swap leftIn = O19SiteLeft ->
    (decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)) (actorRight swap) rightIn) =
      measuredBlock (fst (nativeMeasured target)) ->
    (decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)) (actorLeft swap) leftIn) =
      measuredBlock (snd (nativeMeasured target)) ->
    R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)))
      (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)) (actorRight swap) rightIn) ->
    R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)))
      (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) (decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)) (actorLeft swap) leftIn) ->
    (the (end : SystemState name key value world error ** tape : Transitions first end **
      FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source tape)
      (blockSwapFinal (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target) **
       blockSwapTrace (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target) ** (wholeBlockFiniteDerivation (blockSwapWholeDerivation (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target))))) =
    (cursorFinal (columnCursor (expandedColumns (selectedColumns selected))) **
     cursorTrace (columnCursor (expandedColumns (selectedColumns selected))) **
     cursorDerivation (columnCursor (expandedColumns (selectedColumns selected)))) -> result) ->
  Either
    (a : SystemState name key value world error ** b : SystemState name key value world error ** edge : Transition a b **
     (OccursIn edge (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))),
      Not (transitionAction edge = LAdvance (actorLeft swap),
        Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag)),
      R279BodyOrchestrationAt (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) edge))
    result
r280SelectOwnedReadbacks nameEq keyEq protocol swap source blocks bundle safety unique accept =
  r280SelectOriginalColumns nameEq keyEq protocol swap source blocks bundle safety unique (\selected, target =>
    case r278OwnedBlockReadbacks nameEq keyEq protocol swap source blocks bundle safety unique target of
      (rightIn ** leftIn ** ((rightAt, leftAt), (rightRead, leftRead))) =>
        case r278RetainedOperation nameEq keyEq protocol swap source blocks bundle safety unique target of
          (keptRight ** keptLeft ** ((sawRight, sawLeft), (keepRight, keepLeft))) =>
            accept selected target rightIn leftIn rightAt leftAt rightRead leftRead
              (replace {p = R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)))
            (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))}
            (r279OwnedBlockFromSameSite nameEq keyEq protocol swap source blocks bundle safety unique target keptRight rightIn
              (trans sawRight (sym rightAt))) keepRight)
              (replace {p = R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)))
            (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))}
            (r279OwnedBlockFromSameSite nameEq keyEq protocol swap source blocks bundle safety unique target keptLeft leftIn
              (trans sawLeft (sym leftAt))) keepLeft)
              (r278OwnedRunReadback nameEq keyEq protocol swap source blocks bundle safety unique target))
