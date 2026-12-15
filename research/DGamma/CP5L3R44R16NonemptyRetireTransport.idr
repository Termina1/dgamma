module DGamma.CP5L3R44R16NonemptyRetireTransport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R43RetireAtStamp
import DGamma.CP5L3R44R16OneNativeRetire
import DGamma.CP5L3R44R16OneQuery
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Apply both implications, not merely inhabit their function types.
||| The left and right query consume genuine same-stamp input packets on
||| the opposite Retire orderings. No assertion identifies an output site.
public export
0 l3r44R16NonemptyRetireTransport :
  ( L3R43RetireAtStamp (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach True))) (MkRegistrationGeneration 1 2),
    L3R43RetireAtStamp (the (DecEq Nat) %search) (DPair.fst (DPair.snd (l3r7FixtureReach False))) (MkRegistrationGeneration 1 2))
l3r44R16NonemptyRetireTransport = consume (DPair.fst (l3r16CrossedIdentityInputs False True))
  (l3r44R16OneQuery False) (l3r44R16OneQuery True)
  (DPair.fst (l3r44R16OneNativeRetire False)) (DPair.fst (l3r44R16OneNativeRetire True))
  where
    DecNat : DecEq Nat
    DecNat = %search

    0 consume : {initialL, endL, initialR, endR : SystemState Nat Void (const Unit) Unit Void} ->
      {tapeL : Transitions initialL endL} -> {tapeR : Transitions initialR endR} ->
      (0 inputs : SameOrchestrationModuloGenerated DecNat (the (DecEq Void) %search) tapeL tapeR) ->
      (criterion : L3R43PortableStaticCriterion inputs 1 1 **
        (registrationGeneration (nativeBirthL criterion) = MkRegistrationGeneration 1 2,
         registrationGeneration (nativeBirthR criterion) = MkRegistrationGeneration 1 2)) ->
      (criterion : L3R43PortableStaticCriterion inputs 1 1 **
        (registrationGeneration (nativeBirthL criterion) = MkRegistrationGeneration 1 2,
         registrationGeneration (nativeBirthR criterion) = MkRegistrationGeneration 1 2)) ->
      L3R43RetireAtStamp DecNat tapeL (MkRegistrationGeneration 1 2) ->
      L3R43RetireAtStamp DecNat tapeR (MkRegistrationGeneration 1 2) ->
      (L3R43RetireAtStamp DecNat tapeR (MkRegistrationGeneration 1 2),
       L3R43RetireAtStamp DecNat tapeL (MkRegistrationGeneration 1 2))
    consume {tapeL} {tapeR} _ (fromL ** (stampLL, stampLR)) (fromR ** (stampRL, stampRR)) onL onR =
      (replace {p = \stamp => L3R43RetireAtStamp DecNat tapeR stamp} stampLR
        (nativeRetireForward fromL (replace {p = \stamp => L3R43RetireAtStamp DecNat tapeL stamp} (sym stampLL) onL)),
       replace {p = \stamp => L3R43RetireAtStamp DecNat tapeL stamp} stampRL
        (nativeRetireBackward fromR (replace {p = \stamp => L3R43RetireAtStamp DecNat tapeR stamp} (sym stampRR) onR)))
