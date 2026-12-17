module DGamma.CP5L3R23DropGenerationPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Drop the exact initial segment of the generation scan. The suffix
||| inherits the final environment of the original full scan, not a rescan.
public export
0 l3r23DropGenerationPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {start, site, last : Nat} ->
  {initialLive, currentLive, finalLive : GenerationEnvironment name} ->
  {prior : Transitions initial current} -> {rest : Transitions current finalState} ->
  GenerationTraceScan nameEq start initialLive prior site currentLive ->
  GenerationTraceScan nameEq start initialLive (appendTransitions prior rest) last finalLive ->
  GenerationTraceScan nameEq site currentLive rest last finalLive
l3r23DropGenerationPrefix GenerationTraceScanEnd scanned = scanned
l3r23DropGenerationPrefix (GenerationTraceScanStep edge rest prior) (GenerationTraceScanStep _ _ later) =
  l3r23DropGenerationPrefix prior later
