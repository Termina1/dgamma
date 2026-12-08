module DGamma.L2R25StableReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupPassage
import DGamma.L2R23TailReplay
import DGamma.L2R25StableSchedule
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Uses a source-owned actual child lookup, independent of the current
||| root choice. A copied delay is still internal for this reason alone.
export
0 stableDelayInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {source, end : SystemState name key value world error} ->
  (step : StableDelay name key world error value ne ke owner eligible source end) ->
  RootOrchestrationStep ne (delayEdge step) -> Void
stableDelayInternal {ne} {owner} {source} step external =
  case trans (sym (rootInputHasNoPhaseOwner ne (delayEdge step) external))
    (rewrite childLookup step in cong phaseParentOwner (childOwned step)) of
    Refl impossible

||| The value is the rebuilt grammar, not a proof that a separate replayer
||| returned this trace. The birth count and exact copied word are retained.
public export
record StableReplay (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  {initial, boundary, oldFirst, oldEnd, current : SystemState name key value world error}
  {history : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (n : Nat) {original : Transitions oldFirst oldEnd}
  (0 sourceRun : StableSchedule ne ke owner eligible base n original) where
  constructor MkStableReplay
  copiedEnd : SystemState name key value world error
  copiedTrace : Transitions current copiedEnd
  copiedStable : StableSchedule ne ke owner eligible base n copiedTrace
  0 copiedWord : chainWord original = chainWord copiedTrace
  0 copiedExternal : SameExternalOrchestration ne original copiedTrace
  0 copiedEndpoint : RegistryExtensional name key world error value ne oldEnd copiedEnd
  0 copiedStableSum : stableDelaySum sourceRun = stableDelaySum copiedStable

||| Rebuild a literal Retire across equal live bindings. Same label, actual
||| target, actual lookup, and the original source-only classification.
public export
0 copyDelayWitness : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {oldFirst, oldLast, newFirst, newLast : SystemState name key value world error} ->
  (edge : StableDelay name key world error value ne ke owner eligible oldFirst oldLast) ->
  (0 same : RegistryExtensional name key world error value ne oldFirst newFirst) ->
  (0 valid : registryWellFormed @{ne} @{ke} newFirst = True) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (ORetire (childName edge)) newFirst = Just (ORetireTag, newLast)) ->
  StableDelay name key world error value ne ke owner eligible newFirst newLast
copyDelayWitness edge same valid checked = MkStableDelay (childName edge) (childBefore edge) (childEligible edge)
  (trans (sym (extensionalLookup same (childName edge))) (childLookup edge)) (childOwned edge) valid checked
