module DGamma.CP5L3R62InactivePrefixEntries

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

||| Read empty owner entries on a real prefix of the aligned original.
||| The Corollary-62 path used by R54 sees only checked physical episodes,
||| not this shift's retained or regrouped capture words.
public export
0 l3r62InactivePrefixEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first cut) -> (0 suffix : Transitions cut last) ->
  (0 split : appendTransitions physical suffix = whole) ->
  (0 empty : bindings (registry first) = []) -> AlignedTransitions name key world error value nameEq keyEq whole ->
  TraceIndependent name key world error value keyEq whole -> (0 inactive : installedAt @{nameEq} actor cut = False) ->
  bindings (effectTables (projectEffectState @{nameEq} cut) actor) = []
l3r62InactivePrefixEntries {name} {key} {world} {error} {value} nameEq keyEq actor physical suffix split empty aligned independent inactive =
  case alignedAppendSplit physical suffix (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
    (prefixAligned, _) => l3r54InactiveEntriesFromEmpty nameEq keyEq actor physical empty prefixAligned
      (traceIndependentUnderEmbedding (\hop, occurs => replace {p = OccursIn hop} split
        (appendLeftOccurrenceEmbedding physical suffix hop occurs)) independent) inactive
