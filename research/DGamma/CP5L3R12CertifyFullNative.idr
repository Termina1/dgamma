module DGamma.CP5L3R12CertifyFullNative

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R12CertifyNativeSegment
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12NativeDiscardSegment
import Decidable.Equality

%default total
%unbound_implicits off

||| An empty remainder in the raw plan gives a genuinely ended native leg:
||| eliminate the checked cut suffix rather than assuming it is empty.
public export
0 l3r12CertifyFullNative : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  {startAt, lastAt : Nat} -> {startIndex, lastIndex : RegistrationIndexState Nat} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  L3R12DiscardPlan nameEq startAt startIndex word lastAt lastIndex [] ->
  L3R7CheckedWord nameEq keyEq word tape ->
  L3R12NativeDiscardSegment nameEq startAt startIndex tape lastAt lastIndex
    (the (Transitions end end) NoTransitions)
l3r12CertifyFullNative plan native =
  case l3r12CertifyNativeSegment plan native of
    (cut ** suffix ** (checkedSuffix, segment)) => case checkedSuffix of
      L3R7CheckedEnd => segment
