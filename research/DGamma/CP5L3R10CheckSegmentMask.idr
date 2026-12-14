module DGamma.CP5L3R10CheckSegmentMask

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R10SegmentMask
import Decidable.Equality

%default total
%unbound_implicits off

||| Validate a given projection against the deletion predicate, following both
||| actual checked tapes. The two directions are obligations: every claimed
||| Drop must be positive, and every claimed Keep must be negative. This
||| checker cannot replay an action, choose a role or choose a survivor.
public export
0 l3r10CheckSegmentMask :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {originalFirst, originalEnd, survivorFirst, survivorEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {sourceOps, targetOps : List (Action Nat Void (const Unit) Unit Void)} ->
  {source : Transitions originalFirst originalEnd} -> {survivor : Transitions survivorFirst survivorEnd} ->
  (deletable : Nat -> GenerationEnvironment Nat -> Action Nat Void (const Unit) Unit Void -> Type) ->
  (decide : (site : Nat) -> (live : GenerationEnvironment Nat) ->
    (action : Action Nat Void (const Unit) Unit Void) -> Dec (deletable site live action)) ->
  (site : Nat) -> (live : GenerationEnvironment Nat) -> L3R10SegmentMask sourceOps targetOps ->
  L3R7CheckedWord nameEq keyEq sourceOps source -> L3R7CheckedWord nameEq keyEq targetOps survivor ->
  Maybe (GenerationActionSubsequence nameEq deletable site live source survivor)
l3r10CheckSegmentMask deletable decide site live L3R10MaskEnd L3R7CheckedEnd L3R7CheckedEnd =
  Just GenerationActionSubsequenceEnd
l3r10CheckSegmentMask {nameEq} {keyEq} deletable decide site live (L3R10Keep action mask)
  (L3R7CheckedNext _ sourceTag sourceChecked sourceOps sourceTail sourceWord)
  (L3R7CheckedNext _ targetTag targetChecked targetOps targetTail targetWord) =
  case decide site live action of
    Yes _ => Nothing
    No outside => case l3r10CheckSegmentMask deletable decide (S site)
      (advanceGenerationEnvironment @{nameEq} site action live) mask sourceWord targetWord of
        Nothing => Nothing
        Just later => Just (KeepGenerationAction (Fired nameEq keyEq action sourceTag sourceChecked) sourceTail
          (Fired nameEq keyEq action targetTag targetChecked) targetTail outside Refl later)
l3r10CheckSegmentMask {nameEq} {keyEq} deletable decide site live (L3R10Drop action mask)
  (L3R7CheckedNext _ sourceTag sourceChecked sourceOps sourceTail sourceWord) targetWord =
  case decide site live action of
    No _ => Nothing
    Yes inside => case l3r10CheckSegmentMask deletable decide (S site)
      (advanceGenerationEnvironment @{nameEq} site action live) mask sourceWord targetWord of
        Nothing => Nothing
        Just later => Just (DeleteGenerationAction (Fired nameEq keyEq action sourceTag sourceChecked) sourceTail inside later)
