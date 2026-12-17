module DGamma.CP5L3R54LastOpeningOwnEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5L3R54InactiveEntriesFromEmpty
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| For the named native last Begin, read the empty pre-Begin projection
||| from its actual prefix, not from a first-episode restriction.
public export
0 l3r54LastOpeningOwnEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  bindings (registry first) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  TraceIndependent name key world error value keyEq tape ->
  bindings (effectTables (projectEffectState @{nameEq} (openingPreStart opening)) actor) = []
l3r54LastOpeningOwnEntries {name} {key} {world} {error} {value} nameEq keyEq actor
    (MkLastOpeningResult pre opened prior begin later split _) empty aligned independent =
  case alignedAppendSplit prior (MoreTransitions (beginTransition begin) later)
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
    (priorAligned, _) => case lBeginBoundary nameEq keyEq actor pre opened LBeginTag (beginEquation begin) of
      (_, inactive, _) => l3r54InactiveEntriesFromEmpty nameEq keyEq actor prior empty priorAligned
        (traceIndependentUnderEmbedding (\hop, occurs => replace {p = OccursIn hop} split
          (appendLeftOccurrenceEmbedding prior (MoreTransitions (beginTransition begin) later) hop occurs)) independent)
        inactive
