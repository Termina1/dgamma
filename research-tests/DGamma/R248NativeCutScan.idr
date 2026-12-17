module DGamma.R248NativeCutScan

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import DGamma.R221BABlockShape
import Decidable.Equality

%default total
%unbound_implicits off

||| Scan the prefix of this native tape, preserving the reached state,
||| exact continuation, split proof and full standard scanner evidence.
public export
0 r248NativeCutScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, end : SystemState name key value world error} ->
  (point : Nat) -> (tape : Transitions initial end) ->
  (cut : SystemState name key value world error **
    front : Transitions initial cut ** back : Transitions cut end **
    (appendTransitions front back = tape, GenerationScanResult name key world error value nameEq Z [] front))
r248NativeCutScan nameEq point tape = case r221SplitNative point tape of
  (cut ** front ** back ** split) => (cut ** front ** back ** (split, scanGenerations nameEq Z [] front))
