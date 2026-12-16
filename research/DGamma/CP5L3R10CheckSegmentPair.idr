module DGamma.CP5L3R10CheckSegmentPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10CutCheckedWord
import DGamma.CP5L3R10ScanCheckedPrefix
import DGamma.CP5L3R10SegmentMask
import DGamma.CP5L3R10CheckSegmentMask
import DGamma.CP5L3R10CheckedSegmentPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Validate the prescribed next cuts of two native tapes. No survivor is
||| generated here: the result contains the checked split of that input tape.
public export
0 l3r10CheckSegmentPair :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {sourceFirst, sourceEnd, survivorFirst, survivorEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {sourceOps, survivorOps : List (Action Nat Void (const Unit) Unit Void)} ->
  {source : Transitions sourceFirst sourceEnd} -> {survivor : Transitions survivorFirst survivorEnd} ->
  (deletable : Nat -> GenerationEnvironment Nat -> Action Nat Void (const Unit) Unit Void -> Type) ->
  (decide : (site : Nat) -> (live : GenerationEnvironment Nat) ->
    (action : Action Nat Void (const Unit) Unit Void) -> Dec (deletable site live action)) ->
  (start : Nat) -> (live : GenerationEnvironment Nat) -> (sourceSize, survivorSize : Nat) ->
  L3R10SegmentMask (take sourceSize sourceOps) (take survivorSize survivorOps) ->
  L3R7CheckedWord nameEq keyEq sourceOps source -> L3R7CheckedWord nameEq keyEq survivorOps survivor ->
  Maybe (L3R10CheckedSegmentPair nameEq keyEq deletable start live sourceSize survivorSize
    sourceOps survivorOps source survivor)
l3r10CheckSegmentPair deletable decide start live sourceSize survivorSize mask sourceWord survivorWord =
  case l3r10CutCheckedWord sourceSize sourceWord of
    Nothing => Nothing
    Just (sourceCut ** (sourcePart ** (sourceTail ** (checkedSource, restSource, sourceCount, sourceExact)))) =>
      case l3r10CutCheckedWord survivorSize survivorWord of
        Nothing => Nothing
        Just (survivorCut ** (survivorPart ** (survivorTail ** (checkedSurvivor, restSurvivor, survivorCount, survivorExact)))) =>
          case l3r10CheckSegmentMask deletable decide start live mask checkedSource checkedSurvivor of
            Nothing => Nothing
            Just subsequence => case l3r10ScanCheckedPrefix start live checkedSource of
              (nextOrdinal ** (nextLive ** scanned)) => Just (MkL3R10CheckedSegmentPair sourceCut survivorCut
                sourcePart survivorPart sourceTail survivorTail checkedSource checkedSurvivor restSource restSurvivor
                sourceCount survivorCount sourceExact survivorExact nextOrdinal nextLive scanned subsequence)
