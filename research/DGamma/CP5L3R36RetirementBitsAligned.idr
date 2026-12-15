module DGamma.CP5L3R36RetirementBitsAligned

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R36BackwardA9Retirement
import DGamma.CP5L3R36ForwardA9Retirement
import DGamma.CP5L3R36RetirementAtOriginal
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of the actual bits follows from two positive implications.
||| No A9 inverse law, relative ordering, multiplicity, or raw-map law is
||| used here. Both historical directions are explicit local coordinates.
public export
0 l3r36RetirementBitsAligned :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {liveL, liveR : GenerationEnvironment name} -> {actorL, actorR : name} ->
  {stampL, stampR : RegistrationGeneration name} -> {cellL, cellR : Fiber name key value world error} ->
  GeneratedOrchestrationMatched name key world error value nameEq tapeL tapeR mapping ->
  L3R36RetirementAtOriginal nameEq keyEq tapeL liveL actorL stampL cellL ->
  L3R36RetirementAtOriginal nameEq keyEq tapeR liveR actorR stampR cellR ->
  generationForward mapping stampL = stampR -> generationBackward mapping stampR = stampL ->
  retired cellL = retired cellR
l3r36RetirementBitsAligned {mapping} {actorL} {actorR} {stampL} {stampR} {cellL} {cellR}
  a9 rowL rowR image preimage = observe (retired cellL) (retired cellR) Refl Refl
  where
    0 toRight : retired cellL = True -> retired cellR = True
    toRight applied = case locateWhenRetired rowL applied of
      (source ** (kind, stamped, _)) => l3r36ForwardA9Retirement a9
        (retirementTapeAligned rowR) (retirementTapeScan rowR) source kind actorR stampR
        (trans (cong (generationForward mapping) stamped) image) (retirementStampFound rowR)
        cellR (retirementCellFound rowR)

    0 toLeft : retired cellR = True -> retired cellL = True
    toLeft applied = case locateWhenRetired rowR applied of
      (source ** (kind, stamped, _)) => l3r36BackwardA9Retirement a9
        (retirementTapeAligned rowL) (retirementTapeScan rowL) source kind actorL stampL
        (trans (cong (generationBackward mapping) stamped) preimage) (retirementStampFound rowL)
        cellL (retirementCellFound rowL)

    0 observe : (observedL, observedR : Bool) -> retired cellL = observedL -> retired cellR = observedR ->
      retired cellL = retired cellR
    observe False False readL readR = trans readL (sym readR)
    observe True True readL readR = trans readL (sym readR)
    observe True False readL readR = case trans (sym readR) (toRight readL) of Refl impossible
    observe False True readL readR = case trans (sym readL) (toLeft readR) of Refl impossible
