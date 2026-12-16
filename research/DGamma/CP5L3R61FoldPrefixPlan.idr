module DGamma.CP5L3R61FoldPrefixPlan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5L3R51ProjectionDecEq
import DGamma.CP5L3R61AdvanceRun
import DGamma.CP5L3R61CancelCapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R61Run
import DGamma.CP5L3R60Unload
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Iterate real captured cancellation over a certified physical prefix.
||| Every intermediate representation is a word from the same empty origin;
||| no retained word is submitted to a theorem about checked physical tapes.
public export
0 l3r61FoldPrefixPlan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {physical : Transitions first cut} ->
  {letters : List (L3R61Forward whole)} ->
  (0 empty : bindings (registry first) = []) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  TraceIndependent name key world error value keyEq whole ->
  L3R61PrefixPlan nameEq keyEq whole physical letters ->
  (image : EffectState name key value world **
    (L3R61Run whole letters (projectEffectState @{nameEq} first) image,
     EffectStateRelated keyEq image (projectEffectState @{nameEq} cut)))
l3r61FoldPrefixPlan {first} {nameEq} {keyEq} empty aligned independent (L3R61PrefixStart _ _ _) =
  (projectEffectState @{nameEq} first ** (L3R61Nil, reflexive (EffectStateEquivalence keyEq) (projectEffectState @{nameEq} first)))
l3r61FoldPrefixPlan {keyEq} empty aligned independent (L3R61PrefixFrame _ _ _ edge _ _ _ frame previous) =
  case l3r61FoldPrefixPlan empty aligned independent previous of
    (image ** (retained, related)) => (image ** (retained, transitive (EffectStateEquivalence keyEq) related frame))
l3r61FoldPrefixPlan {nameEq} {keyEq} empty aligned independent (L3R61PrefixAdvance _ _ _ letter sameKeyEq previous) =
  case l3r61FoldPrefixPlan empty aligned independent previous of
    (image ** (retained, related)) =>
      case l3r61AdvanceRun keyEq retained letter sameKeyEq (transitive (EffectStateEquivalence keyEq) related
          (l3r51ProjectionDecEq keyEq nameEq (forwardNameEq letter) (actionBeforeState (forwardOccurrence letter)))) of
        (next ** (newRun, newFrame)) => (next ** (newRun, transitive (EffectStateEquivalence keyEq) newFrame
          (l3r51ProjectionDecEq keyEq (forwardNameEq letter) nameEq (actionAfterState (forwardOccurrence letter)))))
l3r61FoldPrefixPlan empty aligned independent (L3R61PrefixClose _ _ _ closing Refl Refl inventory captured found previous) =
  case l3r61FoldPrefixPlan empty aligned independent previous of
    (image ** (retained, related)) => l3r61CancelCapturedBlock closing empty aligned independent retained related inventory captured found
