module DGamma.CP5L3R12FixtureNativeSegments

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12CertifyFullNative
import DGamma.CP5L3R12CertifyNativeSegment
import DGamma.CP5L3R12FixtureInnerSegment
import DGamma.CP5L3R12FixtureRootSegment
import DGamma.CP5L3R12FixtureTailSegment
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Interpret the three genuine segments on any checked realization of
||| either original word. Both internal cuts and suffix tapes are shared.
public export
0 l3r12FixtureNativeSegments : (side : Bool) -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  L3R7CheckedWord (the (DecEq Nat) %search) keyEq (l3r7FixtureWord side) tape ->
  (cut7 : SystemState Nat Void (const Unit) Unit Void ** tail7 : Transitions cut7 end **
   cut12 : SystemState Nat Void (const Unit) Unit Void ** tail12 : Transitions cut12 end **
   (L3R12NativeDiscardSegment (the (DecEq Nat) %search) 0 emptyRegistrationIndex tape 7
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 7 0 emptyRegistrationIndex (l3r7FixtureWord side)) tail7,
    L3R12NativeDiscardSegment (the (DecEq Nat) %search) 7
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 7 0 emptyRegistrationIndex (l3r7FixtureWord side)) tail7 12
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 12 0 emptyRegistrationIndex (l3r7FixtureWord side)) tail12,
    L3R12NativeDiscardSegment (the (DecEq Nat) %search) 12
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 12 0 emptyRegistrationIndex (l3r7FixtureWord side)) tail12 19
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 19 0 emptyRegistrationIndex (l3r7FixtureWord side))
      (the (Transitions end end) NoTransitions)))
l3r12FixtureNativeSegments side native =
  case l3r12CertifyNativeSegment (l3r12FixtureRootSegment side) native of
    (cut7 ** tail7 ** (from7, rootSegment)) =>
      case l3r12CertifyNativeSegment (l3r12FixtureInnerSegment side) from7 of
        (cut12 ** tail12 ** (from12, innerSegment)) =>
          (cut7 ** tail7 ** cut12 ** tail12 **
            (rootSegment, innerSegment, l3r12CertifyFullNative (l3r12FixtureTailSegment side) from12))
