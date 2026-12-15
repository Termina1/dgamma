module DGamma.CP5L3R11ScanNativeGenerations

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Native generation scan for a supplied dependent tape, not a bilateral
||| registration scanner. In particular it has no discard or match choices.
public export
0 l3r11ScanNativeGenerations :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (ordinal : Nat) -> (live : GenerationEnvironment name) ->
  (tape : Transitions initial finalState) ->
  (last : Nat ** current : GenerationEnvironment name ** GenerationTraceScan nameEq ordinal live tape last current)
l3r11ScanNativeGenerations nameEq ordinal live NoTransitions = (ordinal ** live ** GenerationTraceScanEnd)
l3r11ScanNativeGenerations nameEq ordinal live (MoreTransitions step rest) =
  case l3r11ScanNativeGenerations nameEq (S ordinal)
    (advanceGenerationEnvironment @{nameEq} ordinal (transitionAction step) live) rest of
    (last ** (current ** scan)) => (last ** current ** GenerationTraceScanStep step rest scan)
