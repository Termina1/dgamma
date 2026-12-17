module DGamma.CP5L3R45StaticRetireTransfers

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37PairedGenerationScans
import DGamma.CP5L3R40NativeRetireCriterion
import DGamma.CP5L3R40RetireAtStamp

import DGamma.CP5L3R43FromLegacyRetire
import DGamma.CP5L3R43RetireAtStamp
import DGamma.CP5L3R43ToLegacyRetire
import DGamma.CP5L3R45StaticBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Static bit agreement at the two readbacks supplies both implications
||| between existence of portable Retire packets at these exact births.
||| No global occurrence matcher, order, Remove or existence is assumed.
public export
0 l3r45StaticRetireTransfers :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  {actorL, actorR : name} -> {cellL, cellR : Fiber name key value world error} ->
  (births : L3R45StaticBirths inputs actorL actorR cellL cellR) ->
  ( L3R43RetireAtStamp nameEq tapeL (registrationGeneration (staticBirthL births)) ->
    L3R43RetireAtStamp nameEq tapeR (registrationGeneration (staticBirthR births)),
    L3R43RetireAtStamp nameEq tapeR (registrationGeneration (staticBirthR births)) ->
    L3R43RetireAtStamp nameEq tapeL (registrationGeneration (staticBirthL births)) )
l3r45StaticRetireTransfers inputs alignedL alignedR {cellL} {cellR} births =
  case l3r37PairedGenerationScans (generatedRegistrationTree inputs) of
    ((_ ** scanL), (_ ** scanR)) =>
      case fst (l3r40NativeRetireCriterion (generatedGenerationBijection inputs) scanL scanR alignedL alignedR
        (staticBirthL births) (staticBirthR births) (staticCurrentL births) (staticCurrentR births)
        (staticChildImage births) cellL (observedLeft births) cellR (observedRight births)) (bitObservation births) of
          (toRight, toLeft) =>
            ( \packet => replace {p = \stamp => L3R43RetireAtStamp nameEq tapeR stamp} (staticChildImage births)
                (l3r43FromLegacyRetire (toRight (l3r43ToLegacyRetire packet))),
              \packet => l3r43FromLegacyRetire (toLeft (l3r43ToLegacyRetire
                (replace {p = \stamp => L3R43RetireAtStamp nameEq tapeR stamp} (sym (staticChildImage births)) packet))) )
