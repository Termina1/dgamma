module DGamma.CP5O19ExpandedCoreReachSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedWholeSpike
import DGamma.CP5O19WholeBlockSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5O19PaperBranchCompletenessSpike
import DGamma.CP5O19SameChainAssemblySpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19ExpandedAssemblySpike
import DGamma.CP5O19RootInputSeparationSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Immutable child/root parent and component across actual source/reached
||| cuts: recover each real native birth by the empty-origin theorem, and
||| compare the reached birth's replay origin by original birth uniqueness.
export
0 o19ReplayCutMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, sourceLast, targetLast, a, b : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (target : Transitions first targetLast) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourcePrefix : Transitions first a) -> (sourceTail : Transitions a sourceLast) ->
  appendTransitions sourcePrefix sourceTail = source ->
  (targetPrefix : Transitions first b) -> (targetTail : Transitions b targetLast) ->
  appendTransitions targetPrefix targetTail = target ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (actor : name) -> (old, reached : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry a) = Just old -> lookupFiber @{nameEq} actor (registry b) = Just reached ->
  (fiberParent old, fiberComponent old) = (fiberParent reached, fiberComponent reached)
o19ReplayCutMetadata {name} {key} {world} {error} {value} nameEq keyEq protocol source target chain
  sourcePrefix sourceTail sourceExact targetPrefix targetTail targetExact sourceBundle targetBundle unique actor old reached sourceFound targetFound =
  uniqueRawBirthMetadata name key world error value nameEq keyEq source unique actor
    (fiberParent old) (fiberParent reached) (fiberComponent old) (fiberComponent reached)
    (rawMetadataBirthAtPrefix name key world error value nameEq keyEq source sourcePrefix sourceTail sourceExact
      (fst (alignedAppendSplit sourcePrefix sourceTail (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym sourceExact) (replayAligned sourceBundle)))) (replayInitialEmpty sourceBundle) actor old sourceFound)
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain)
      (rawMetadataBirthAtPrefix name key world error value nameEq keyEq target targetPrefix targetTail targetExact
        (fst (alignedAppendSplit targetPrefix targetTail (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym targetExact) (replayAligned targetBundle)))) (replayInitialEmpty targetBundle) actor reached targetFound))
