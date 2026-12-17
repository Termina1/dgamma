module DGamma.CP5L3R23NativeGenerationProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R11GeneratedLiveAdvance
import DGamma.CP5L3R11PlainLiveAdvance
import DGamma.CP5O20GlobalActivationHistorySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget the accepted scanner's classifications, keeping its exact original
||| tape and final live projection. No independently computed environment is used.
public export
0 l3r23NativeGenerationProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {site : Nat} ->
  {index, finalIndex : RegistrationIndexState name} ->
  {tape : Transitions first finalState} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq site index tape finalIndex events ->
  (last : Nat ** GenerationTraceScan nameEq site (indexedLiveGenerations index)
    tape last (indexedLiveGenerations finalIndex))
l3r23NativeGenerationProjection {site} O20ActivationScanEnd =
  (site ** GenerationTraceScanEnd)
l3r23NativeGenerationProjection {nameEq} {site} {index} {finalIndex}
  (O20ActivationScanOrdinary action edge rest shape ordinary later) =
    case l3r23NativeGenerationProjection later of
      (last ** tail) => (last ** GenerationTraceScanStep edge rest
        (replace {p = \env => GenerationTraceScan nameEq (S site) env
          rest last (indexedLiveGenerations finalIndex)}
          (trans (l3r11PlainLiveAdvance nameEq site action index)
            (cong (\observed => advanceGenerationEnvironment @{nameEq} site observed
              (indexedLiveGenerations index)) (sym shape))) tail))
l3r23NativeGenerationProjection {nameEq} {site} {index} {finalIndex}
  (O20ActivationScanDeleted {child} {parent} {component} edge rest shape discarded later) =
    case l3r23NativeGenerationProjection later of
      (last ** tail) => (last ** GenerationTraceScanStep edge rest
        (replace {p = \env => GenerationTraceScan nameEq (S site) env
          rest last (indexedLiveGenerations finalIndex)}
          (trans (fst (l3r11GeneratedLiveAdvance nameEq site child parent component index))
            (cong (\observed => advanceGenerationEnvironment @{nameEq} site observed
              (indexedLiveGenerations index)) (sym shape))) tail))
l3r23NativeGenerationProjection {nameEq} {site} {index} {finalIndex}
  (O20ActivationScanRetained {child} {parent} {component} edge rest shape retained later) =
    case l3r23NativeGenerationProjection later of
      (last ** tail) => (last ** GenerationTraceScanStep edge rest
        (replace {p = \env => GenerationTraceScan nameEq (S site) env
          rest last (indexedLiveGenerations finalIndex)}
          (trans (snd (l3r11GeneratedLiveAdvance nameEq site child parent component index))
            (cong (\observed => advanceGenerationEnvironment @{nameEq} site observed
              (indexedLiveGenerations index)) (sym shape))) tail))
