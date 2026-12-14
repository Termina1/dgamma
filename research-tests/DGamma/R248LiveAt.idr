module DGamma.R248LiveAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import DGamma.R248NativeCutScan
import Decidable.Equality

%default total
%unbound_implicits off

||| Current generations at the physical prefix cut, using the standard
||| scanner on the independently split native cells, not a paired map.
public export
0 r248LiveAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, end : SystemState name key value world error} ->
  Nat -> Transitions initial end -> GenerationEnvironment name
r248LiveAt nameEq point tape = scanFinalLive (snd (snd (snd (snd (r248NativeCutScan nameEq point tape)))))
