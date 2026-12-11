module DGamma.R225LegacyMacroReplay

import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R225LegacyLayoutProducer
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| A macro consumer replaces the Cartesian-only step carrier with a real
||| indexed legacy result. The order and intermediate trace are shared
||| literally, and the coordinate maps compose in native execution order.
public export
data LegacyMacroReplay :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {before, after : List name} -> CertifiedActorPermutation name before after ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  Transitions initial sourceLast -> Transitions initial targetLast -> NameBijection Nat -> Type where
  LegacyMacroDone :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {order : List name} -> {initial, end : SystemState name key value world error} ->
    (0 trace : Transitions initial end) ->
    LegacyMacroReplay name key world error value nameEq keyEq protocol (ActorPermutationDone {order}) trace trace identityNameBijection
  LegacyMacroNext :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {before, between, after : List name} ->
    {swap : AdjacentActorOrderSwap name before between} -> {rest : CertifiedActorPermutation name between after} ->
    {initial, sourceLast, middleLast, targetLast : SystemState name key value world error} ->
    {source : Transitions initial sourceLast} -> {middle : Transitions initial middleLast} -> {target : Transitions initial targetLast} ->
    {left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source} ->
    {right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source} ->
    {local, later : NameBijection Nat} ->
    (0 step : LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source middle left right local) ->
    (0 restRun : LegacyMacroReplay name key world error value nameEq keyEq protocol rest middle target later) ->
    LegacyMacroReplay name key world error value nameEq keyEq protocol (ActorPermutationStep swap rest) source target
      (composeNameBijection local later)

||| Fold at the literal intermediate trace. No Cartesian certificates or
||| equality of end states are synthesized from the actor order alone.
export
0 legacyMacroReplayKernel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coordinates : NameBijection Nat} ->
  (run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coordinates) ->
  MacroBoundaryKernel name key world error value nameEq keyEq identityNameBijection coordinates source target
legacyMacroReplayKernel nameEq keyEq (LegacyMacroDone trace) = macroBoundaryIdentity nameEq keyEq trace
legacyMacroReplayKernel nameEq keyEq (LegacyMacroNext {local} {later} step rest) =
  macroBoundaryCompose nameEq keyEq identityNameBijection identityNameBijection local later
    (cursorLegacyKernel step) (legacyMacroReplayKernel nameEq keyEq rest)

||| The separate literal external relation, not the physical origin map.
export
0 legacyMacroLiteralInputs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coordinates : NameBijection Nat} ->
  (run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coordinates) ->
  SameExternalOrchestration nameEq source target
legacyMacroLiteralInputs nameEq keyEq run = macroEdgeLiteralInputs (legacyMacroReplayKernel nameEq keyEq run)

||| The checked quotient/control endpoint from the same boundary fold.
export
0 legacyMacroEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coordinates : NameBijection Nat} ->
  (run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coordinates) ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq identityNameBijection sourceLast targetLast
legacyMacroEndpoint nameEq keyEq run = macroEdgeEndpoint (legacyMacroReplayKernel nameEq keyEq run)
