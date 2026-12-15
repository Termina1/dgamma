module DGamma.R265AppliedGuard

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R265GuardFailure
import DGamma.R265PairPermit
import DGamma.R265SealedStep
import Decidable.Equality

%default total
%unbound_implicits off

||| Refusal preserves the literal failure. Success extends this same
||| guard result by one real native node on the exact returned tape.
public export
data R265AppliedGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (owner : name) -> {request : Action name key value world error} ->
  (view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request) ->
  Either (R265GuardFailure nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet))) (suffixHead view))
    (R265PairPermit nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet))) (suffixHead view)) -> Type where
  R265StoppedHere :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {request : Action name key value world error} ->
    {view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request} ->
    (failure : R265GuardFailure nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet))) (suffixHead view)) ->
    R265AppliedGuard packet owner view (Left failure)
  R265AdvancedHere :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {request : Action name key value world error} ->
    {view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request} ->
    {permit : R265PairPermit nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet))) (suffixHead view)} ->
    (node : R265SealedStep packet view) ->
    (next : R258RootCursor name key world error value protocol nameEq keyEq source root component origin (S position)) ->
    (0 tapeIsNative : the (end : SystemState name key value world error ** Transitions initial end)
      (cursorFinal (rootCursor next) ** cursorTrace (rootCursor next)) = (replayedFinal (sealedReplay node) ** swappedTrace (sealedReplay node))) ->
    (0 extension : NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      (cursorTrace (rootCursor packet)) (cursorTrace (rootCursor next))) -> R265AppliedGuard packet owner view (Right permit)
