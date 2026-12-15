module DGamma.R277SelectedRightBody

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19OneSidedColumnsSpike
import DGamma.R264LocatedBodyAlignment
import DGamma.R277RightCoreChildDistinct
import DGamma.R277RightCoreLabels
import DGamma.R277RightCoreVeto
import DGamma.R277SourceRightCut

%default total
%unbound_implicits off

||| On the original selected right block, assemble the accepted input to
||| the one-sided columns, or keep a checked veto at an actual body member.
public export
0 r277SelectedRightBody :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  Either
    (a : SystemState name key value world error ** b : SystemState name key value world error ** edge : Transition a b **
     (OccursIn edge (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
      R277RightCoreVeto nameEq keyEq (actorLeft swap) (actorRight swap) edge))
    (O19SelectedAttachedBody name key world error value nameEq (actorRight swap) (actorLeft swap)
      (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
r277SelectedRightBody nameEq keyEq protocol swap source blocks bundle safety unique =
  case r277SourceRightCut (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) of
    (end ** core ** tail ** (exact, grammar, ordered)) =>
      case r277RightCoreLabels nameEq keyEq (actorLeft swap) (actorRight swap) core grammar
        (fst (alignedAppendSplit core tail
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym exact)
            (r264LocatedBodyAlignment (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (replayAligned bundle)))))
        (r277RightCoreChildDistinct nameEq keyEq protocol swap source blocks bundle safety unique core tail exact) of
          Left (a ** b ** edge ** (there, veto)) => Left (a ** b ** edge **
            (replace {p = OccursIn edge} exact (appendLeftOccurrenceEmbedding core tail edge there), veto))
          Right inspect => Right (MkO19SelectedAttachedBody end core tail exact grammar ordered
            (o19OneSidedNativeLabels (O19ExpandedRightLabel (actorLeft swap) (actorRight swap)) inspect))
