module DGamma.R277SourceSelectedColumns

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.CP5O19ArbitraryAttachedOrderSpike
import DGamma.CP5O19PaperLeftGrammarSpike
import DGamma.R275BlockImageRetention
import DGamma.R276OneSidedAttachedRetention
import DGamma.R276OneSidedAttachedResidue
import DGamma.R277RightCoreVeto
import DGamma.R277SelectedColumnsCertificate
import DGamma.R277SelectedPaperLeft
import DGamma.R277SelectedRightBody

%default total
%unbound_implicits off

||| Inspect both actual source selections. On success construct the one
||| licensed columns value and use that very argument in both R276 readers.
||| No reached placement, equal word, or additional replay is accepted.
public export
0 r277SourceSelectedColumns :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  Either
    (a : SystemState name key value world error ** b : SystemState name key value world error ** edge : Transition a b **
     (OccursIn edge (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))),
      Not (transitionAction edge = LAdvance (actorLeft swap),
        Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag))))
    (Either
      (a : SystemState name key value world error ** b : SystemState name key value world error ** edge : Transition a b **
       (OccursIn edge (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
        R277RightCoreVeto nameEq keyEq (actorLeft swap) (actorRight swap) edge))
      (R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique))
r277SourceSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique =
  case r277SelectedPaperLeft (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) of
    Left veto => Left veto
    Right paper => case r277SelectedRightBody nameEq keyEq protocol swap source blocks bundle safety unique of
      Left veto => Right (Left veto)
      Right attached => Right (Right (readRun paper attached
        (o19PaperLabelsReconstructCore (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) paper)
        (o19OneSidedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique paper attached) Refl))
  where
    0 sl : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    sl = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 sr : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    sr = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 readRun :
      (paper : O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace sl)) ->
      (attached : O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap) (blockBody sr)) ->
      (leftCore : ActorLifecycleCore nameEq (actorLeft swap) (blockBody sl)) ->
      (run : O19ExpandedColumns name key world error value protocol nameEq keyEq source
        (traceBeforeBlock sl) (o19ActionWord (actorBlockTrace sl)) (o19ActionWord (actorBlockTrace sr)) (o19ActionWord (traceAfterBlock sr))) ->
      run = o19OneSidedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique paper attached ->
      R277SelectedColumnsCertificate name key world error value nameEq keyEq protocol swap source blocks bundle safety unique
    readRun paper attached leftCore run exact =
      case r276OneSidedAttachedRetention nameEq keyEq protocol swap source blocks bundle safety unique leftCore attached run of
        (whole ** (keepRight, keepLeft)) =>
          case r276OneSidedAttachedResidue nameEq keyEq protocol swap source blocks bundle safety unique leftCore attached run of
            (ordered ** (emptyGap, equalSuffix)) =>
              MkR277SelectedColumnsCertificate {nameEq} {keyEq} {protocol} {swap} {source} {blocks} {bundle} {safety} {unique}
                paper leftCore attached run exact
                (measuredBlock (fst (o19MeasureSelectedAttachedPair nameEq keyEq protocol source sl sr
                  (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached run)))
                (measuredBlock (snd (o19MeasureSelectedAttachedPair nameEq keyEq protocol source sl sr
                  (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety) bundle unique leftCore attached run)))
                Refl Refl whole keepRight keepLeft ordered emptyGap equalSuffix
