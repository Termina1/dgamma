module DGamma.CP5L3R14IteratorInverseOutput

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

||| One genuine yielded inverse, captured at its own birth effect state
||| and applied at an arbitrary (possibly different) origin.
public export
0 l3r14IteratorInverseOutput :
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {tape : Transitions first end} -> {actor : Nat} ->
  (keyEq : DecEq Void) -> (stage : IteratorStage Nat Void Unit Void (const Unit) actor tape) ->
  (birth : EffectState Nat Void (const Unit) Unit) ->
  L3R14OutputCertificate keyEq (traceGeneratorMap (IteratorYieldedGenerator stage birth))
l3r14IteratorInverseOutput keyEq stage birth origin = case l3r7NoKeyStageYields stage of
  (continuation ** read) => case read birth of
    (output ** inverse ** (observed, inverseTotal)) => case inverseTotal origin of
      (restored ** actual) => (restored **
        (runInverse stage birth origin observed actual, l3r7NoKeyEffectsEqual keyEq restored origin))
  where
    0 runInverse : (source : IteratorStage Nat Void Unit Void (const Unit) actor tape) ->
      (capture, state : EffectState Nat Void (const Unit) Unit) ->
      {output, restored : EffectState Nat Void (const Unit) Unit} ->
      {inverse : PartialEffectMap Nat Void (const Unit) Unit} ->
      {continuation : IteratorContinuation Void (const Unit) Unit Void} ->
      iteratorStageOutcome source capture = Just (IteratorYielded output inverse continuation) ->
      inverse state = Just restored ->
      traceGeneratorMap (IteratorYieldedGenerator source capture) state = Just restored
    runInverse (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) capture state exact ran = rewrite exact in ran
