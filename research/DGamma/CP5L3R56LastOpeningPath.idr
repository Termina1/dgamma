module DGamma.CP5L3R56LastOpeningPath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5L3R56BeginProjection
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56InactivePathFromEmpty
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Reach the actual post-Begin cut of the surviving opening. Its
||| pre-Begin prefix lives strictly on this same untrimmed original tape.
public export
0 l3r56LastOpeningPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  (0 empty : bindings (registry first) = []) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  TraceIndependent name key world error value keyEq tape ->
  L3R56ForeignPath keyEq actor tape (projectEffectState @{nameEq} first) (projectEffectState @{nameEq} (openingStart opening))
l3r56LastOpeningPath {name} {key} {world} {error} {value} nameEq keyEq actor {tape}
    (MkLastOpeningResult pre opened prior begin later split _) empty aligned independent =
  case alignedAppendSplit prior (MoreTransitions (beginTransition begin) later)
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
    (priorAligned, _) => case lBeginBoundary nameEq keyEq actor pre opened LBeginTag (beginEquation begin) of
      (_, inactive, _) => l3r56ComposePath
        (l3r56InactivePathFromEmpty nameEq keyEq actor tape empty priorAligned
          (\hop, occurs => replace {p = OccursIn hop} split
            (appendLeftOccurrenceEmbedding prior (MoreTransitions (beginTransition begin) later) hop occurs)) independent inactive)
        (L3R56Bridge (l3r56BeginProjection nameEq keyEq actor begin) L3R56Stay)
