module DGamma.CP5ReachedPruneInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R46ReachedSupportActive
import DGamma.CP5ReachedEmptyRows
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native data used by actual Lemma-57 leaf pruning. Empty inactive rows
||| can come either from a silent native recovery proof or from exact
||| cancellation of a witnessed paper word (Theorem 61/Corollary 62).
public export
record ReachedPruneData {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
  {initial, final : SystemState name key value world error} (trace : Transitions initial final) where
  constructor MkReachedPruneData
  0 pruneAligned : AlignedTransitions name key world error value ne ke trace
  0 pruneDiscipline : RegistrationDiscipline protocol ne trace
  0 pruneValid0 : registryWellFormed @{ne} @{ke} initial = True
  0 pruneEmpty0 : bindings (registry initial) = []
  0 pruneQuiet : quiet @{ne} @{ke} final = True
  0 pruneHealthy : noFailedFibers final = True
  0 pruneTotal : TraceComponentsTotal ne ke trace
  0 pruneFresh : UniqueRawNameInsertions name key world error value ne ke trace
  0 pruneEmptyInactive : (actor : name) -> installedAt @{ne} actor final = False ->
    bindings (effectTables (projectEffectState @{ne} final) actor) = []

public export
0 pruneReachedFromEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  ReachedPruneData ne ke protocol trace -> ReachedFromEmpty name key world error value ne ke final
pruneReachedFromEmpty {initial} {trace} dataAtEnd = MkReachedFromEmpty initial trace
  (pruneAligned dataAtEnd) (pruneEmpty0 dataAtEnd) (pruneValid0 dataAtEnd)

export
0 pruneSupportActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  ReachedPruneData ne ke protocol trace -> SupportMatchesActive ne ke final
pruneSupportActive {ne} {ke} {protocol} {final} dataAtEnd =
  l3r46ReachedSupportActive ne ke protocol final (pruneReachedFromEmpty dataAtEnd)
    (pruneDiscipline dataAtEnd) (pruneQuiet dataAtEnd) (pruneHealthy dataAtEnd) (pruneTotal dataAtEnd)

export
0 silentPruneData : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  ReachedTapeData ne ke protocol trace -> ReachedPruneData ne ke protocol trace
silentPruneData {ne} {ke} {trace} source = MkReachedPruneData
  (reachedAligned source) (reachedDiscipline source) (reachedValid0 source) (reachedEmpty0 source)
  (reachedQuiet source) (reachedHealthy source) (reachedTotal source) (reachedFresh source)
  (\actor => reachedInactiveEntriesFromEmpty ne ke actor trace (reachedEmpty0 source)
    (reachedAligned source) (reachedSilent source))

public export
record ReachedPruneInputs {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR}
  (protocol : RegistrationProtocol key value world error)
  (inputs : SameOrchestrationModuloGenerated ne ke left right) where
  constructor MkReachedPruneInputs
  0 pruneSourceL : ReachedPruneData ne ke protocol left
  0 pruneSourceR : ReachedPruneData ne ke protocol right
  0 pruneA9 : GeneratedOrchestrationPaired name key world error value ne left right (generatedGenerationBijection inputs)

||| The control-specific part of endpoint comparison. Birth metadata and
||| retirement are supplied by the actual retained-generation scanner.
public export
0 ReachedOrdinaryPair : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> NameBijection name -> SystemState name key value world error ->
  SystemState name key value world error -> Type
ReachedOrdinaryPair ne rho endL endR = (actor : name) -> (cellL, cellR : Fiber _ _ _ _ _) ->
  lookupFiber @{ne} actor (registry endL) = Just cellL ->
  lookupFiber @{ne} (renameForward rho actor) (registry endR) = Just cellR ->
  fiberComponent cellL = fiberComponent cellR -> ParentRelatedBy rho (fiberParent cellL) (fiberParent cellR) ->
  retired cellL = retired cellR -> FiberRelatedBy rho cellL cellR
