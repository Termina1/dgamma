module DGamma.CP5L3R12CertifyNativeSegment

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R12CheckedHead
import DGamma.CP5L3R12CloseFromSite
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12UnconsCheckedWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the native segment, cut state, and checked cut suffix. Raw plan
||| elimination and native head inversion are separate; no CP3 bilateral
||| constructor, correspondence premise, or second tape is used here.
public export
0 l3r12CertifyNativeSegment : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  {startAt, cutAt : Nat} -> {startIndex, cutIndex : RegistrationIndexState Nat} ->
  {word, cutWord : List (Action Nat Void (const Unit) Unit Void)} ->
  L3R12DiscardPlan nameEq startAt startIndex word cutAt cutIndex cutWord ->
  L3R7CheckedWord nameEq keyEq word tape ->
  (cut : SystemState Nat Void (const Unit) Unit Void ** suffix : Transitions cut end **
    (L3R7CheckedWord nameEq keyEq cutWord suffix,
     L3R12NativeDiscardSegment nameEq startAt startIndex tape cutAt cutIndex suffix))
l3r12CertifyNativeSegment {first} {tape} L3R12PlanEnd native =
  (first ** tape ** (native, L3R12NativeEnd))
l3r12CertifyNativeSegment (L3R12PlanSkip {action} ordinary rest) native =
  case l3r12UnconsCheckedWord native of
    L3R12Uncons edge tail exact nativeTail => case l3r12CertifyNativeSegment rest nativeTail of
      (cut ** suffix ** (checkedSuffix, segment)) =>
        (cut ** suffix ** (checkedSuffix, L3R12NativeSkip action edge tail exact ordinary segment))
l3r12CertifyNativeSegment {startIndex} (L3R12PlanDrop {ordinal} {child} {parent} {component} activation activated closes rest) native =
  case l3r12UnconsCheckedWord native of
    L3R12Uncons edge tail exact nativeTail => case l3r12CertifyNativeSegment rest nativeTail of
      (cut ** suffix ** (checkedSuffix, segment)) =>
        (cut ** suffix ** (checkedSuffix, L3R12NativeDrop {child} {parent} {component} edge tail exact
          (l3r12CloseFromSite {ordinal} startIndex activation activated nativeTail closes) segment))
