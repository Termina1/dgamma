module DGamma.CP5L3R11ScannerLiveProjection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R11GeneratedLiveAdvance
import DGamma.CP5L3R11PlainLiveAdvance
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget the scanner's classification, not the original transitions.
||| The output environment is the scanner's own final live projection.
public export
0 l3r11ScannerLiveProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, end : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {tape : Transitions start end} -> L3R6DiscardSideScan nameEq ordinal index tape finalIndex ->
  (finalOrdinal : Nat ** GenerationTraceScan nameEq ordinal (indexedLiveGenerations index)
    tape finalOrdinal (indexedLiveGenerations finalIndex))
l3r11ScannerLiveProjection {ordinal} L3R6DiscardSideEnd = (ordinal ** GenerationTraceScanEnd)
l3r11ScannerLiveProjection {nameEq} {ordinal} {index}
  (L3R6DiscardSideSkip action step rest exact scanned) =
    case l3r11ScannerLiveProjection scanned of
      (last ** tailScan) =>
        (last ** GenerationTraceScanStep step rest
          (replace {p = \environment => GenerationTraceScan nameEq (S ordinal) environment
            rest last (indexedLiveGenerations finalIndex)}
            (trans (l3r11PlainLiveAdvance nameEq ordinal action index)
              (cong (\op => advanceGenerationEnvironment @{nameEq} ordinal op (indexedLiveGenerations index)) (sym exact)))
            tailScan))
l3r11ScannerLiveProjection {nameEq} {ordinal} {index}
  (L3R6DiscardSideClosed {child} {parent} {component} step rest exact _ scanned) =
    case l3r11ScannerLiveProjection scanned of
      (last ** tailScan) =>
        (last ** GenerationTraceScanStep step rest
          (replace {p = \environment => GenerationTraceScan nameEq (S ordinal) environment
            rest last (indexedLiveGenerations finalIndex)}
            (trans (fst (l3r11GeneratedLiveAdvance nameEq ordinal child parent component index))
              (cong (\op => advanceGenerationEnvironment @{nameEq} ordinal op (indexedLiveGenerations index)) (sym exact)))
            tailScan))
l3r11ScannerLiveProjection {nameEq} {ordinal} {index}
  (L3R6DiscardSideRetained {child} {parent} {component} step rest exact _ scanned) =
    case l3r11ScannerLiveProjection scanned of
      (last ** tailScan) =>
        (last ** GenerationTraceScanStep step rest
          (replace {p = \environment => GenerationTraceScan nameEq (S ordinal) environment
            rest last (indexedLiveGenerations finalIndex)}
            (trans (snd (l3r11GeneratedLiveAdvance nameEq ordinal child parent component index))
              (cong (\op => advanceGenerationEnvironment @{nameEq} ordinal op (indexedLiveGenerations index)) (sym exact)))
            tailScan))
