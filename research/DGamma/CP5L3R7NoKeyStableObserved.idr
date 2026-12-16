module DGamma.CP5L3R7NoKeyStableObserved

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP5L3R7NoKeyEffectsEqual
import DGamma.CP5L3R7NoKeyStageYields
import DGamma.Metatheory
import DGamma.Unified
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume the actual foreign map observation at the EXACT production
||| IteratorOutcomeStableUnder family. A real foreign success is compared
||| using the native stage's common continuation and both total inverses.
export
0 l3r7NoKeyStableObserved : (keyEq : DecEq Void) ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {actor : Nat} -> {tape : Transitions first end} ->
  (stage : IteratorStage Nat Void Unit Void (const Unit) actor tape) ->
  (foreign : PartialEffectMap Nat Void (const Unit) Unit) ->
  (origin : EffectState Nat Void (const Unit) Unit) ->
  (observed : Maybe (EffectState Nat Void (const Unit) Unit)) ->
  (0 actual : foreign origin = observed) -> IteratorOutcomeStableUnder keyEq stage foreign origin
l3r7NoKeyStableObserved keyEq stage foreign origin Nothing actual = rewrite actual in ()
l3r7NoKeyStableObserved keyEq stage foreign origin (Just moved) actual =
  rewrite actual in
  case l3r7NoKeyStageYields stage of
    (continuation ** read) => case read moved of
      (leftAfter ** leftUndo ** (leftYield, leftTotal)) => case read origin of
        (rightAfter ** rightUndo ** (rightYield, rightTotal)) =>
          rewrite leftYield in rewrite rightYield in IteratorSuccessfulYieldsAgree Refl
            (agree leftUndo rightUndo leftTotal rightTotal)
  where
    0 agree : (left, right : PartialEffectMap Nat Void (const Unit) Unit) ->
      ((state : EffectState Nat Void (const Unit) Unit) ->
        (out : EffectState Nat Void (const Unit) Unit ** left state = Just out)) ->
      ((state : EffectState Nat Void (const Unit) Unit) ->
        (out : EffectState Nat Void (const Unit) Unit ** right state = Just out)) ->
      PartialMapsEquivalent (EffectStateEquivalence keyEq) left right
    agree left right l r origin = case l origin of
      (outL ** exactL) => case r origin of
        (outR ** exactR) => rewrite exactL in rewrite exactR in
          PartialDefined (l3r7NoKeyEffectsEqual keyEq outL outR)
