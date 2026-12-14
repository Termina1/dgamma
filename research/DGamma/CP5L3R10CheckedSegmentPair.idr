module DGamma.CP5L3R10CheckedSegmentPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| One validated segment on each exact tape, plus both original remainders.
||| The next segment starts at the *source* generation scan's returned cut.
public export
record L3R10CheckedSegmentPair
  (nameEq : DecEq Nat) (keyEq : DecEq Void)
  (deletable : Nat -> GenerationEnvironment Nat -> Action Nat Void (const Unit) Unit Void -> Type)
  (start : Nat) (live : GenerationEnvironment Nat) (sourceSize, survivorSize : Nat)
  (sourceOps, survivorOps : List (Action Nat Void (const Unit) Unit Void))
  {sourceFirst, sourceEnd, survivorFirst, survivorEnd : SystemState Nat Void (const Unit) Unit Void}
  (source : Transitions sourceFirst sourceEnd) (survivor : Transitions survivorFirst survivorEnd) where
  constructor MkL3R10CheckedSegmentPair
  sourceCut : SystemState Nat Void (const Unit) Unit Void
  survivorCut : SystemState Nat Void (const Unit) Unit Void
  sourcePart : Transitions sourceFirst sourceCut
  survivorPart : Transitions survivorFirst survivorCut
  sourceTail : Transitions sourceCut sourceEnd
  survivorTail : Transitions survivorCut survivorEnd
  0 sourcePartWord : L3R7CheckedWord nameEq keyEq (take sourceSize sourceOps) sourcePart
  0 survivorPartWord : L3R7CheckedWord nameEq keyEq (take survivorSize survivorOps) survivorPart
  0 sourceRemainderWord : L3R7CheckedWord nameEq keyEq (drop sourceSize sourceOps) sourceTail
  0 survivorRemainderWord : L3R7CheckedWord nameEq keyEq (drop survivorSize survivorOps) survivorTail
  0 sourceCutLength : transitionCount sourcePart = sourceSize
  0 survivorCutLength : transitionCount survivorPart = survivorSize
  0 sourceCutExact : appendTransitions sourcePart sourceTail = source
  0 survivorCutExact : appendTransitions survivorPart survivorTail = survivor
  nextOrdinal : Nat
  nextLive : GenerationEnvironment Nat
  0 sourceScan : GenerationTraceScan nameEq start live sourcePart nextOrdinal nextLive
  0 segmentSubsequence : GenerationActionSubsequence nameEq deletable start live sourcePart survivorPart
