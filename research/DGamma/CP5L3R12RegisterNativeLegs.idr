module DGamma.CP5L3R12RegisterNativeLegs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12FoldLeftNative
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RightOnlySpine
import Decidable.Equality

%default total
%unbound_implicits off

||| First complete the right-only spine, then extend it with the left leg.
||| No generation-map equation is needed: all births here are discarded,
||| not paired or queued. No raw action word or evaluator is an input.
public export
0 l3r12RegisterNativeLegs :
  {nameEq : DecEq Nat} -> (mapping : RegistrationGenerationBijection Nat) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {leftAt, rightAt : Nat} -> {leftIndex, rightIndex : RegistrationIndexState Nat} ->
  L3R12NativeDiscardSegment nameEq 0 emptyRegistrationIndex left leftAt leftIndex
    (the (Transitions leftEnd leftEnd) NoTransitions) ->
  L3R12NativeDiscardSegment nameEq 0 emptyRegistrationIndex right rightAt rightIndex
    (the (Transitions rightEnd rightEnd) NoTransitions) ->
  RegistrationCorrespondenceByGeneration nameEq mapping left right
l3r12RegisterNativeLegs mapping {leftIndex} {rightIndex} left right =
  MkRegistrationCorrespondenceByGeneration leftIndex rightIndex
    (l3r12FoldLeftNative left (l3r12RightOnlySpine right))
