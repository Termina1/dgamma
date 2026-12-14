module DGamma.CP5L3R10SealSegmentPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10CheckedSegmentPair
import Decidable.Equality

%default total
%unbound_implicits off

||| Exhausting both checked words promotes the independently checked prefixes
||| to the whole two indexed remainder tapes. A shorter chosen segment cannot
||| silently stand in for the whole suffix.
public export
0 l3r10SealSegmentPair :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {sourceFirst, sourceEnd, survivorFirst, survivorEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {sourceOps, survivorOps : List (Action Nat Void (const Unit) Unit Void)} ->
  {source : Transitions sourceFirst sourceEnd} -> {survivor : Transitions survivorFirst survivorEnd} ->
  {deletable : Nat -> GenerationEnvironment Nat -> Action Nat Void (const Unit) Unit Void -> Type} ->
  {start : Nat} -> {live : GenerationEnvironment Nat} -> {sourceSize, survivorSize : Nat} ->
  (segment : L3R10CheckedSegmentPair nameEq keyEq deletable start live sourceSize survivorSize sourceOps survivorOps source survivor) ->
  L3R7CheckedWord nameEq keyEq [] (sourceTail segment) -> L3R7CheckedWord nameEq keyEq [] (survivorTail segment) ->
  (GenerationTraceScan nameEq start live source (nextOrdinal segment) (nextLive segment),
    GenerationActionSubsequence nameEq deletable start live source survivor)
l3r10SealSegmentPair {nameEq} {deletable} {start} {live} {survivor}
  (MkL3R10CheckedSegmentPair sourceCut survivorCut sourcePart survivorPart _ _
    checkedSource checkedSurvivor remSource remSurvivor sourceCount survivorCount sourceExact survivorExact
    nextOrdinal nextLive scanned filtered) L3R7CheckedEnd L3R7CheckedEnd =
  (replace {p = \tape => GenerationTraceScan nameEq start live tape nextOrdinal nextLive}
      (trans (sym (currentBirthTraceAppendEmpty Nat Void Unit Void (const Unit) sourcePart)) sourceExact) scanned,
    replace {p = \tape => GenerationActionSubsequence nameEq deletable start live tape survivor}
      (trans (sym (currentBirthTraceAppendEmpty Nat Void Unit Void (const Unit) sourcePart)) sourceExact)
      (replace {p = \tape => GenerationActionSubsequence nameEq deletable start live sourcePart tape}
        (trans (sym (currentBirthTraceAppendEmpty Nat Void Unit Void (const Unit) survivorPart)) survivorExact) filtered))
