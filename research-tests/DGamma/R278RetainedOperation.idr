module DGamma.R278RetainedOperation

import Data.List.Elem
import Data.Nat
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
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.R275BlockImageRetention
import DGamma.R276MeasuredPairRetention
import DGamma.R277SelectedColumnsCertificate
import DGamma.R278NativeReached
import DGamma.R278MeasuredSelectionPair
import DGamma.R278TargetSite
import DGamma.R278ClassifyNativeSite
import DGamma.R278OriginalSiteMember
import DGamma.R278TargetSiteStart
import DGamma.R278OwnedMeasuredSite
import DGamma.R278OwnedReached
import DGamma.R278OwnedDecomposition
import DGamma.R278OwnedOperation
import DGamma.R278OwnedBlockReadbacks

%default total
%unbound_implicits off

||| Restore physical image retention at the actual operational selections.
||| The proofs use the operation's own certified finite chain and the exact
||| measured readbacks. No equality of independently built Whole records.
public export
0 r278RetainedOperation :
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
  (rightIn : Elem (actorRight swap) targetOrder ** leftIn : Elem (actorLeft swap) targetOrder **
    ((r278TargetSite swap rightIn = O19SiteRight, r278TargetSite swap leftIn = O19SiteLeft),
     (R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)))
        (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
        (decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)) (actorRight swap) rightIn),
      R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)))
        (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
        (decomposedBlock (blockSwapBlocks (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)) (actorLeft swap) leftIn))))
r278RetainedOperation nameEq keyEq protocol swap source blocks bundle safety unique target =
  case r278OwnedBlockReadbacks nameEq keyEq protocol swap source blocks bundle safety unique target of
    (rightIn ** leftIn ** (sites, (rightRead, leftRead))) =>
      case r276MeasuredPairRetention whole (fst (nativeMeasured target)) (snd (nativeMeasured target)) of
        (keepRight, keepLeft) => (rightIn ** leftIn ** (sites,
          (replace {p = R275BlockImageRetention (wholeBlockFiniteDerivation whole)
              (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))} (sym rightRead) keepRight,
           replace {p = R275BlockImageRetention (wholeBlockFiniteDerivation whole)
              (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))} (sym leftRead) keepLeft)))
  where
    0 whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks bundle safety
      (blockSwapTrace (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target))
    whole = blockSwapWholeDerivation (r278OwnedOperation nameEq keyEq protocol swap source blocks bundle safety unique target)
