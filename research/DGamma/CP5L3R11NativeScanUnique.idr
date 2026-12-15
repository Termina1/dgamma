module DGamma.CP5L3R11NativeScanUnique

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Native generation scans on the same dependent tape and initial index have
||| the same ordinal and live keys. No equality of proof tokens is needed.
public export
0 l3r11NativeScanUnique :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, end : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {ordinal, lastL, lastR : Nat} ->
  {live, endL, endR : GenerationEnvironment name} -> {tape : Transitions start end} ->
  GenerationTraceScan nameEq ordinal live tape lastL endL ->
  GenerationTraceScan nameEq ordinal live tape lastR endR ->
  (lastL = lastR, endL = endR)
l3r11NativeScanUnique GenerationTraceScanEnd GenerationTraceScanEnd = (Refl, Refl)
l3r11NativeScanUnique (GenerationTraceScanStep _ _ left) (GenerationTraceScanStep _ _ right) =
  l3r11NativeScanUnique left right
