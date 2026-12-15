module DGamma.CP5L3R14IteratorForwardOutput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7NoKeyEffectsEqual
import DGamma.CP5L3R7NoKeyStageYields
import DGamma.CP5L3R14OutputCertificate
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual indexed iterator stage, including the reachable continuation
||| selected by the native stage certificate. The forward generator returns
||| the exact yielded state at this input.
public export
0 l3r14IteratorForwardOutput :
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first end} -> {actor : Nat} ->
  (keyEq : DecEq Void) -> (stage : IteratorStage Nat Void Unit Void (const Unit) actor tape) ->
  L3R14OutputCertificate keyEq (traceGeneratorMap (IteratorForwardGenerator stage))
l3r14IteratorForwardOutput keyEq stage origin = case l3r7NoKeyStageYields stage of
  (continuation ** read) => case read origin of
    (output ** inverse ** (observed, _)) => (output **
      (forward stage origin observed, l3r7NoKeyEffectsEqual keyEq output origin))
  where
    0 forward : (source : IteratorStage Nat Void Unit Void (const Unit) actor tape) ->
      (state : EffectState Nat Void (const Unit) Unit) ->
      {output : EffectState Nat Void (const Unit) Unit} ->
      {inverse : PartialEffectMap Nat Void (const Unit) Unit} ->
      {continuation : IteratorContinuation Void (const Unit) Unit Void} ->
      iteratorStageOutcome source state = Just (IteratorYielded output inverse continuation) ->
      traceGeneratorMap (IteratorForwardGenerator source) state = Just output
    forward (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) state exact = rewrite exact in Refl
